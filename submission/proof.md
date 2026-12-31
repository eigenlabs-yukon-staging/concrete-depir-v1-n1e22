# Split download: half of the database on each server, no query

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is the simplest two-server scheme that
> uses the asymmetric-storage floor of §4.3 (`S_1 + S_2 ≥ n`): server 1 stores the first half of the database,
> server 2 stores the second half, the client sends nothing, and each server returns its whole half. Every
> quantity below is exact for the circuits described. `costs.py` evaluates the theorem (§5) and lists the native
> point (§6).

Notation. `w = 32768` (one block). For an integer `n0 ≥ 2` put `h1 = ⌈n0/2⌉`, `h2 = ⌊n0/2⌋` (so `h1 + h2 = n0`,
`h1, h2 ≥ 1`) and `ℓ = ⌈log₂ n0⌉ = (n0 − 1).bit_length() ≥ 1`. The database is `x = (x_0, …, x_{n0−1})`.

## 0. The theorem

**Theorem.** For every integer `n0 ≥ 2` there is a two-server PIR scheme for databases of `n0` bits, with perfect
correctness (`ε_c = 0`) and perfect one-server privacy (`ε_p = 0`), whose circuits have, for each server
`j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `h_j` |
| `R_j` (read nodes) | `⌈h_j / w⌉` |
| `B_j` (distinct blocks read) | `⌈h_j / w⌉` |
| `U_j` (distinct stored bits used) | `h_j` |
| `G_A,j` (answer gates) | `0` |
| `G_P,j` (preprocessing gates) | `0` |
| `C_q,j` (query length) | `0` |
| `C_a,j` (answer length) | `h_j` |

and, for the client,

    G_Q = 0,        G_R = 3·(n0 − 1).

All of these are exact values (none is an upper bound). Since `h1 ≥ h2`, server 1 is the costlier server on
every axis (or they tie), and the scored costs of the native point are

    W = w·⌈h1/w⌉,   S = h1,   C = h1,   L = 3·(n0 − 1),   P = h1,

with `kc = kp = perfect`. There are no other side conditions.

**Listed native point.** `n0 = 10^22`. Then `h1 = h2 = 5·10^21 = 2^21·5^22`, which is divisible by
`w = 2^15`, so `R_j = B_j = 5·10^21 / 32768 = 152,587,890,625,000,000` and

    W = 5,000,000,000,000,000,000,000      S = 5,000,000,000,000,000,000,000
    C = 5,000,000,000,000,000,000,000      L = 29,999,999,999,999,999,999,997
    P = 5,000,000,000,000,000,000,000

At grid size `n = 10^22` the board uses this point as is (rules §5.1 padding conversion with `n0 = n`, no padding
needed). `S = ⌈n/2⌉` is exactly the lower storage limit of §4.3, so the candidate is within the limits.

## 1. The scheme

**Index.** The index `i ∈ [n0]` arrives as `ℓ` wires `i_0, …, i_{ℓ−1}` holding its unsigned binary value, least
significant bit first. No other encoding is computed.

**Stored structures (preprocessing).** Server 1 stores `DS_1 = (x_0, …, x_{h1−1})`, so bit position `t` of `DS_1`
is `x_t` (`0 ≤ t < h1`). Server 2 stores `DS_2 = (x_{h1}, …, x_{n0−1})`, so bit position `t` of `DS_2` is
`x_{h1+t}` (`0 ≤ t < h2`). Each `DS_j` is a substring of the input `x`: the preprocessing circuit is wiring with no
gates (`G_P,j = 0`), and storing costs `S_j = h_j` (one per bit written). There is one copy of one structure per
server, starting at bit position 0, so there are no alignment gaps. Block `b` of `DS_j` is bit positions
`[b·w, (b+1)·w)`; positions `≥ S_j` of the last block are not stored and read as constant zeros (rules §3).
No server keeps any other state; servers use no coins.

**Query.** The query circuit has no gates and outputs two empty messages: `q_1` and `q_2` are bit strings of the
fixed public length `0` (`C_q,j = 0`). The client's state is its index wires. Client coins: none.

**Answer.** The answer circuit of server `j` has `R_j = ⌈h_j/w⌉` read nodes, read node `b` (`b = 0, …, R_j − 1`)
having the empty offset vector and the hard-wired constant base `b`, i.e. it reads block `b`. Every address lies in
`[0, ⌈S_j/w⌉)` on every execution. The answer `a_j` is the first `h_j` output wires of the concatenation of the
read outputs in order of `b`: answer bit `t` (`0 ≤ t < h_j`) is output wire `t − b·w` of read node `b = ⌊t/w⌋`,
which carries bit position `t` of `DS_j`. The output wires of the last read node at positions `≥ S_j` (constant
zeros, not stored) feed nothing. The answer circuit has no gates: `G_A,j = 0`, `C_a,j = h_j`.

**Reconstruction.** Concatenate `a_1 ‖ a_2` into `n0` leaves `ℓ_0, …, ℓ_{n0−1}`: `ℓ_t = a_1[t]` for `t < h1` and
`ℓ_t = a_2[t − h1]` for `t ≥ h1`. By the layout, `ℓ_t = x_t`. The client outputs `ℓ_i` using the multiplexer tree
`build_mux_tree` of `costs.py` (the same construction as the challenge's reference `M`, `reference_circuits.py`
`build_mux_tree`, with one-bit strings):

```
items := [ℓ_0, ..., ℓ_{n0-1}];  level := 0
while |items| > 1:
    next := []
    for a = 0, 2, 4, ... while a + 1 < |items|:
        next.append( MUX(i_level, items[a], items[a+1]) )
    if |items| is odd: next.append(items[last])          # carried up unchanged, no gate
    items := next;  level := level + 1
output items[0]
```

where `MUX(s, a, b) = a ⊕ (s ∧ (a ⊕ b))` (value `b` if `s = 1`, else `a`) is three gates: `g1 = a ⊕ b`,
`g2 = s ∧ g1`, `g3 = a ⊕ g2`.

## 2. Correctness

Fix `x` and `i < n0`. By the layout and the answer circuits, leaf `ℓ_t = x_t` for all `t`.

**Lemma 1 (the tree selects leaf `i`).** Before the iteration with `level = L` (`L = 0, 1, …`), item `k` of
`items` covers the leaf range `J_{L,k} = [k·2^L, min((k+1)·2^L, n0))`, and its value equals `ℓ_{k·2^L + (i mod 2^L)}`
whenever `i ∈ J_{L,k}`. Moreover every item except possibly the last covers exactly `2^L` leaves, and in that case its
value equals `ℓ_{k·2^L + (i mod 2^L)}` for every `i` (the leaf index is always `< n0`).

*Proof.* For `L = 0` item `k` is `ℓ_k` and `J_{0,k} = {k}`. Step `L → L+1`: new item `k'` is either
`MUX(i_L, items[2k'], items[2k'+1])` or, for the odd last item, `items[2k']` carried up. In the first case
`items[2k']` is not last, so it covers exactly `2^L` leaves and equals `ℓ_{2k'·2^L + (i mod 2^L)}` for every `i`.
If `i ∈ J_{L+1,k'}`, then bit `L` of `i` decides the half: if `i_L = 0`, `i ∈ J_{L,2k'}` and the MUX outputs
`items[2k'] = ℓ_{k'·2^{L+1} + (i mod 2^{L+1})}`; if `i_L = 1`, `i ∈ J_{L,2k'+1}` and the MUX outputs `items[2k'+1]`,
which by induction equals `ℓ_{(2k'+1)·2^L + (i mod 2^L)} = ℓ_{k'·2^{L+1} + (i mod 2^{L+1})}`. A carried item has
`J_{L+1,k'} = J_{L,2k'}` (as `(2k'+1)·2^L ≥ n0`), and for `i` in it `i mod 2^{L+1} = i mod 2^L`. Full coverage is
preserved because pairs of full items, or the pair `(full, any)` that is not last, cover exactly `2^{L+1}` leaves. ∎

The loop ends with one item covering `[0, n0)` after exactly `ℓ` levels (the number of items goes from `n0` to
`⌈n0/2⌉` per level, and `⌈n0/2^L⌉ = 1` first at `L = ⌈log₂ n0⌉ = ℓ`), so it uses exactly the index wires
`i_0, …, i_{ℓ−1}`, and by Lemma 1 the output is `ℓ_i = x_i`. This holds for every database, index and (absent)
coins: correctness is perfect, `ε_c = 0`, declared `kc = perfect`.

## 3. Privacy

Server `j`'s view is `DS_j` (a fixed function of `x`), its coins (none), the query `q_j`, the blocks it reads and
the answer it sends. The query is the empty string for every index and every client coin string, the read
addresses are constants, and the answer is a fixed function of `DS_j`. Hence for every database and every two
indices `i, i'` each server's complete view has exactly the same distribution (a point mass): the statistical
distance is `0`, privacy is perfect, declared `kp = perfect`.

## 4. Exact quantities

**Storage, preprocessing.** `S_j = h_j` bits, written once; `G_P,j = 0`; so `P_j = h_j`. Both structures are
substrings of `x`, so `S_1 + S_2 = n0`; the board's §4.3 lower limit `⌈n/2⌉` is met with equality by `S = h1` at
`n0 = n` even.

**Reads.** `R_j = ⌈h_j/w⌉` read nodes with distinct constant addresses `0, …, R_j − 1`, so `B_j = R_j` on every
execution (this is also `⌈S_j/w⌉`). Every stored position `t < h_j` is an output wire of read node `⌊t/w⌋` that
feeds the answer output `t`, so `U_j = h_j = S_j`. There are no adaptive reads.

**Messages.** `C_q,j = 0`, `C_a,j = h_j`.

**Answer gates.** None: `G_A,j = 0`, so `W_j = w·⌈h_j/w⌉`.

**Query gates.** None: `G_Q = 0`.

**Reconstruction gates: `G_R = 3·(n0 − 1)` exactly.**

1. *Number of MUX calls.* Each MUX call replaces two items by one and a carried item does not change the count,
   so going from `n0` items to one takes exactly `n0 − 1` MUX calls.
2. *Each MUX call creates exactly three new gates.* The circuit has no constants and no NOT nodes; every item is
   either a leaf (a distinct input wire) or the `g3` output of an earlier MUX, and every item is consumed as an
   argument by exactly one MUX call (it is then removed from `items`). Consider `MUX(s, a, b)` with `s = i_L`.
   `g1 = a ⊕ b`: `a ≠ b` are distinct non-constant wires, neither is the negation of the other (there are no NOT
   nodes), and XOR depends on both, so the builder neither folds it nor finds it in its memo (the only gates
   ever built with argument `a` are this `g1` and this MUX's `g3`, and likewise `b` appears only here, since
   items are consumed once). `g2 = s ∧ g1`: `g1` is new and different from the index input `s`, so `g2` is new.
   `g3 = a ⊕ g2`: `g2` is new, so `g3` is new. Hence no folding or merging ever happens.
3. *All gates feed the output.* The MUX outputs form a tree whose root is the circuit output, and within a MUX
   `g1 → g2 → g3`, with `g3` the MUX output.

So the circuit has exactly `3·(n0 − 1)` gates, all reachable from the output. `costs.py` builds this circuit with
`build_reconstruct(n0)` and asserts the count `3·(n0 − 1)` for `n0 = 2, …, 12`; the closed form is used at the
listed point (it is a closed form, not a procedure-defined count).

## 5. No padding (rules §5)

1. *Stored bits.* Every stored bit is output by the answer on every execution (`U_j = S_j`); there are no
   headers, copies or alignment gaps.
2. *Message bits.* There are no query bits. Answer bit `t` of `a_j` equals database bit `x_{t}` (server 1) or
   `x_{h1+t}` (server 2); the client uses it when `i` is that position (Lemma 1), and no two answer bits are equal
   on every execution (they are distinct database bits, and the database is arbitrary).
3. *Removable gates or reads.* No read can be removed: read node `b` carries the stored bits `[b·w, min((b+1)w,
   S_j))`, which are answer outputs. For the client, fix a MUX at level `L` combining items `A = items[2k']` (a full
   subtree of `2^L` leaves) and `B = items[2k'+1]`, with `s = i_L`. Every index in its range `J_{L+1,k'}` is valid
   (`< n0`), both halves are non-empty, and for such an index the circuit output equals this MUX's output (Lemma 1
   applied to its ancestors). The value of any item is always one of the leaves it covers (each MUX outputs one of its two
   inputs), so when `s = 0` the value `b` is a database bit other than `x_i` and can be chosen freely too. For `i ∈ J_{L,2k'+1}` (so `s = 1`) the values `a = x_{i−2^L}` and `b = x_i` are two
   distinct database bits that can be chosen freely, and for `i ∈ J_{L,2k'}` (`s = 0`) `a = x_i`. Replacing a gate
   by a constant, an input or a negated input changes the output on some valid execution:
   - `g1 = a ⊕ b` → `0`: output `a`, wrong for `s = 1`, `a ≠ b`; → `1`: output `a ⊕ s`, wrong for `s = 1`, `a = b`;
     → `a`: `a ∧ ¬s`, wrong for `s = 1`, `b = 1`; → `¬a`: `a ∨ s`, wrong for `s = 1`, `b = 0`; → `b`: wrong for
     `s = 1`, `a = b = 1`; → `¬b`: wrong for `s = 1`, `a = b = 0`.
   - `g2 = s ∧ g1` → `0`: output `a`, wrong for `s = 1`, `a ≠ b`; → `1`: `¬a`, wrong for `s = 0`; → `s`: `a ⊕ s`,
     wrong for `s = 1`, `a = b`; → `¬s`: wrong for `s = 0`; → `g1`: output `b`, wrong for `s = 0`, `a ≠ b`;
     → `¬g1`: output `¬b`, wrong for `s = 1`.
   - `g3 = a ⊕ g2` → `0` or `1`: constant output, wrong for some `x`; → `a`: wrong for `s = 1`, `a ≠ b`;
     → `¬a`: wrong for `s = 0`; → `g2`: wrong for `s = 0`, `a = 1`; → `¬g2`: wrong for `s = 0`, `a = 0`.
   There are no NOT gates, so no absorbable NOT. `costs.py` also runs an exhaustive single-gate output-level scan
   (`odc_scan`, replacements `{0, 1, a, ¬a, b, ¬b}` for every gate, over every valid input: every index `< n0` and
   every database) for `n0 = 2, …, 10` and finds no removable gate. The answer, query and preprocessing circuits
   have no gates.
4. *Static duplicate reads.* The `R_j` read nodes of server `j` have distinct constant addresses.
5. *Error-only subcircuits.* None; the scheme is perfect.

## 6. The cost script and the small-case test (rules §8.5)

`costs.py` (standard library, exact integers, deterministic) exposes `point(n0)`, which evaluates exactly the
theorem's expressions, `native_points()` (the single point `n0 = 10^22`), `small_case_test()`, and the JSON
stdin/stdout entrypoint (`{"mode": "small_case_test"}`, `{"mode": "size", "k": 22}`). `small_case_test()`:

- builds the reconstruction circuit with `build_reconstruct(n0)` — the code path whose structure is counted — for
  every `n0 = 2, …, 12` (these cover both parities of `n0`, power-of-two and non-power-of-two leaf counts and the
  carried-odd-item branch), asserts its size equals `3·(n0 − 1)` and that `point(n0)` reports the same `G_R`;
- evaluates it, bit-sliced, on every valid input (every index `i < n0` and every database `x ∈ {0,1}^{n0}`) against
  the direct computation `x_i` (131,072 executions in total with the protocol runs below);
- runs the exhaustive single-gate ODC scan for `n0 ≤ 10` and asserts it finds nothing;
- for `n0 ≤ 9` and block widths `w ∈ {1, 2, 3, 4, 32768}`, simulates the whole protocol: builds `DS_1` and `DS_2`
  from `x`, executes the answer circuits' constant-address reads (zero-filled tail of the last block), forms the
  answers, runs the reconstruction circuit and checks the output equals `x_i` for every database and index; it
  also asserts every read address is in range.

It runs in about 3 seconds.

## 7. Relation to published constructions; what is new

This is the folklore "trivial" PIR (download the database), split between two servers that store complementary
halves; each half is a one-server trivial scheme, which is perfectly private for its server because nothing is
sent to it. The multiplexer tree is the challenge's reference `M` construction. Nothing here is mathematically
new. What the submission adds to the board is the exact, fully specified point at the information-theoretic
storage floor: with `S = P = ⌈n/2⌉` it is optimal for storage and for preprocessing (§4.3 forces
`S ≥ ⌈n/2⌉` and `P ≥ S`), and it gives the first feasible point (`W = n/2`) for the storage budgets
`σ ∈ {1, 1.1, 2, 4}` of §6.2, which no current board point meets.
