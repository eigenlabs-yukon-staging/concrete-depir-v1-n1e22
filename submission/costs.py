#!/usr/bin/env python3
"""Cost script: the two-server "split download" scheme (half the database per server, no query).

Standard library only, exact integers, deterministic.

Theorem (proof.md section 0).  For every integer n0 >= 2, with h1 = ceil(n0/2), h2 = floor(n0/2) and
w = 32768, there is a two-server PIR scheme for n0-bit databases with perfect correctness and perfect privacy
whose per-server quantities are, for server j in {1, 2},

    S_j = h_j,  R_j = B_j = ceil(h_j / w),  U_j = h_j,  G_A,j = 0,  G_P,j = 0,  C_q,j = 0,  C_a,j = h_j,

and whose client has G_Q = 0 and G_R = 3 (n0 - 1).

`native_points()` lists the declared native points; `small_case_test()` builds the reconstruction circuit
with the same code (`build_reconstruct`) used for the closed form, evaluates it on every valid input at small
parameters, checks the gate count, runs an exhaustive single-gate output-level ODC scan, and simulates the whole
protocol (layout, reads, answers, reconstruction) on every database and index for small n0 and several block
widths.
"""
from itertools import product

W = 32768


# ----------------------------------------------------------------------------- the cost theorem
def halves(n0):
    return (n0 + 1) // 2, n0 // 2


def point(n0, w=W):
    if n0 < 2:
        raise ValueError("needs n0 >= 2")
    servers = []
    for h in halves(n0):
        R = -(-h // w)
        servers.append(dict(S=h, R=R, B=R, U=h, GA=0, GP=0, Cq=0, Ca=h))
    return dict(family="split-download", variant="halves", params=dict(n0=n0), n0=n0,
                servers=servers, GQ=0, GR=3 * (n0 - 1), kc="perfect", kp="perfect")


# Declared native points.  At n = 10^22 the point with n0 = 10^22 is used as is (pad conversion with n0 = n).
PARAMS = [10 ** 22]


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(n0, w) for n0 in PARAMS]


def point_id(p):
    return "half%d" % p["n0"] if p["n0"] != 10 ** 22 else "half1e22"


# ----------------------------------------------------------------------------- circuit builder
ZERO, ONE = -1, -2


class Circuit:
    """Gates of at most two inputs; folds constants, single-argument tables, f(x, x), f(x, NOT x) and merges
    identical gates (the same simplifications as the challenge's reference builder)."""

    def __init__(self):
        self.nodes = []
        self.memo = {}
        self.inputs = []

    def input(self):
        self.nodes.append(("in",))
        self.inputs.append(len(self.nodes) - 1)
        return len(self.nodes) - 1

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        if self.nodes[a][0] == "not":
            return self.nodes[a][1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); u = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); u = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return u if (g0, g1) == (0, 1) else self.NOT(u)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                u, g0, g1 = b, f(1, 0), f(0, 1)
            else:
                u, g0, g1 = a, f(0, 1), f(1, 0)
            if g0 == g1:
                return ONE if g0 else ZERO
            return u if (g0, g1) == (0, 1) else self.NOT(u)
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):
            if table == 0b1100: return a
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)

    def MUX(self, s, a, b):
        """s ? b : a  =  a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def reachable(self, outputs):
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            nd = self.nodes[v]
            if nd[0] == "g":
                stack += [u for u in nd[2:] if u >= 0]
            elif nd[0] == "not" and nd[1] >= 0:
                stack.append(nd[1])
        return seen

    def size(self, outputs):
        return sum(1 for v in self.reachable(outputs) if self.nodes[v][0] != "in")


def build_mux_tree(c, leaves, t):
    """Select leaves[t] with index wires t (LSB first): level by level, pair items (0,1), (2,3), ...
    with MUX(t[level], left, right); an odd last item is carried up unchanged."""
    items = list(leaves)
    level = 0
    while len(items) > 1:
        nxt = []
        for a in range(0, len(items) - 1, 2):
            nxt.append(c.MUX(t[level], items[a], items[a + 1]))
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def index_width(n0):
    return max(1, (n0 - 1).bit_length())


def build_reconstruct(n0):
    """Reconstruction circuit: inputs are the index wires (ceil(log2 n0) of them, LSB first) followed by the
    answer a_1 (h1 wires) and the answer a_2 (h2 wires).  Leaf t of the multiplexer tree is a_1[t] for t < h1
    and a_2[t - h1] otherwise, i.e. database bit t.  Output: leaf i."""
    c = Circuit()
    ell = index_width(n0)
    idx = [c.input() for _ in range(ell)]
    h1, h2 = halves(n0)
    a1 = [c.input() for _ in range(h1)]
    a2 = [c.input() for _ in range(h2)]
    out = build_mux_tree(c, a1 + a2, idx)
    return c, idx, a1, a2, out


# ----------------------------------------------------------------------------- bit-sliced evaluation
def eval_sliced(c, assign, mask, override=None):
    """assign: dict input-node -> bit-sliced int.  override: (node, function(vals) -> int)."""
    val = {ZERO: 0, ONE: mask}
    val.update(assign)
    for v, nd in enumerate(c.nodes):
        if nd[0] == "in":
            pass
        elif nd[0] == "g":
            t, a, b = nd[1], val[nd[2]], val[nd[3]]
            r = 0
            if t & 1: r |= ~a & ~b
            if t & 2: r |= ~a & b
            if t & 4: r |= a & ~b
            if t & 8: r |= a & b
            val[v] = r & mask
        else:
            val[v] = ~val[nd[1]] & mask
        if override is not None and override[0] == v:
            val[v] = override[1](val) & mask
    return val


def all_inputs_sliced(n0):
    """Every valid input of the reconstruction circuit: every index i < n0 and every database x in {0,1}^n0
    (the answers are the two halves of x).  Returns (columns per input wire, mask, list of (i, x))."""
    c, idx, a1, a2, out = build_reconstruct(n0)
    ell = len(idx)
    execs = [(i, x) for i in range(n0) for x in range(1 << n0)]
    cols = {}
    for e, (i, x) in enumerate(execs):
        for p in range(ell):
            if (i >> p) & 1:
                cols[idx[p]] = cols.get(idx[p], 0) | (1 << e)
        for t, wv in enumerate(a1 + a2):
            if (x >> t) & 1:
                cols[wv] = cols.get(wv, 0) | (1 << e)
    for wv in idx + a1 + a2:
        cols.setdefault(wv, 0)
    return c, out, cols, (1 << len(execs)) - 1, execs


def odc_scan(n0):
    """Exhaustive single-gate output-level ODC scan of the reconstruction circuit over every valid input:
    for every gate, replacement by 0, 1, a, NOT a, b, NOT b (a, b its inputs) must change the output on some
    valid input.  Returns the list of removable gates (expected empty)."""
    c, out, cols, mask, execs = all_inputs_sliced(n0)
    ref = eval_sliced(c, cols, mask)[out]
    found = []
    for g in sorted(c.reachable([out])):
        nd = c.nodes[g]
        if nd[0] == "in":
            continue
        if nd[0] == "not":
            found.append((g, "standalone NOT"))
            continue
        a, b = nd[2], nd[3]
        reps = [("0", lambda v: 0), ("1", lambda v: -1),
                ("a", lambda v, a=a: v[a]), ("~a", lambda v, a=a: ~v[a]),
                ("b", lambda v, b=b: v[b]), ("~b", lambda v, b=b: ~v[b])]
        for name, fn in reps:
            if eval_sliced(c, cols, mask, override=(g, fn))[out] == ref:
                found.append((g, name))
    return found


# ----------------------------------------------------------------------------- protocol simulation
def simulate(n0, w):
    """Run the whole protocol of proof.md section 1 for every database x in {0,1}^n0 and every index i < n0,
    with block width w: build DS_1, DS_2, execute the answer circuits (reads at constant addresses
    0..ceil(h_j/w)-1, positions >= S_j of the last block read as 0), then the reconstruction circuit."""
    h = halves(n0)
    c, idx, a1, a2, out = build_reconstruct(n0)
    ell = len(idx)
    checks = 0
    for x in range(1 << n0):
        bits = [(x >> t) & 1 for t in range(n0)]
        DS = [bits[:h[0]], bits[h[0]:]]
        answers = []
        for j in (0, 1):
            S = len(DS[j])
            assert S == h[j]
            R = -(-S // w)
            got = []
            for addr in range(R):                               # read node at constant address addr
                assert 0 <= addr < -(-S // w)
                block = [DS[j][addr * w + u] if addr * w + u < S else 0 for u in range(w)]
                got += block
            ans = got[:S]                                       # C_a,j = h_j output wires
            assert len(ans) == h[j]
            answers.append(ans)
        for i in range(n0):
            assign = {}
            for p in range(ell):
                assign[idx[p]] = (i >> p) & 1
            for t, wv in enumerate(a1):
                assign[wv] = answers[0][t]
            for t, wv in enumerate(a2):
                assign[wv] = answers[1][t]
            res = eval_sliced(c, assign, 1)[out]
            assert res == bits[i], (n0, w, x, i)
            checks += 1
    return checks


SMALL_N0 = list(range(2, 13))


def small_case_test(verbose=False):
    total = 0
    for n0 in SMALL_N0:
        c, idx, a1, a2, out = build_reconstruct(n0)
        # gate count of the built circuit equals the closed form G_R = 3 (n0 - 1)
        assert c.size([out]) == 3 * (n0 - 1), ("G_R", n0, c.size([out]))
        assert point(n0)["GR"] == c.size([out])
        # every valid input: output = x_i
        cc, o, cols, mask, execs = all_inputs_sliced(n0)
        val = eval_sliced(cc, cols, mask)[o]
        expect = 0
        for e, (i, x) in enumerate(execs):
            if (x >> i) & 1:
                expect |= 1 << e
        assert val == expect, ("function", n0)
        total += len(execs)
        # no single-gate output-level redundancy
        if n0 <= 10:
            f = odc_scan(n0)
            assert f == [], ("odc", n0, f)
        # whole protocol, several block widths (including the real w)
        if n0 <= 9:
            for w in (1, 2, 3, 4, W):
                total += simulate(n0, w)
        if verbose:
            print("n0=%d ok" % n0)
    # closed forms at the declared points
    for p in native_points():
        n0 = p["n0"]
        h1, h2 = halves(n0)
        assert p["servers"][0]["S"] + p["servers"][1]["S"] == n0
        assert p["servers"][0]["R"] == -(-h1 // W) and p["servers"][1]["R"] == -(-h2 // W)
    return total


def scores(n):
    """Board conversions for the declared points at grid size n (pad when n0 >= n)."""
    out = []
    for p in native_points():
        if p["n0"] < n:
            continue
        s = p["servers"]
        out.append(dict(
            id=point_id(p),
            W=max(W * x["R"] + x["GA"] for x in s), S=max(x["S"] for x in s),
            C=max(x["Cq"] + x["Ca"] for x in s), L=p["GQ"] + p["GR"], P=max(x["S"] + x["GP"] for x in s)))
    return out


# --- Yukon llm-verifier Docker initial_runs entrypoint (stdin JSON -> stdout JSON) ---
def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            print(point_id(p), p["servers"], p["GQ"], p["GR"])
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        print(_json.dumps({"mode": "small_case_test", "passed": True, "checked": checked,
                           "small_n0": SMALL_N0}))
    elif mode == "size":
        k = int(req["k"])
        out = []
        for p in native_points():
            s1, s2 = p["servers"]
            out.append({
                "id": point_id(p),
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p", "kp": "p",
            })
        sc = [{kk: str(v) for kk, v in d.items()} for d in scores(10 ** k)]
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "scores": sc}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
