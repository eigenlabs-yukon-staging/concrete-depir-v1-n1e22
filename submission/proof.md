# Part I — Theorem 1: finite differences with 4 KiB records and a pair-XOR client (n = 10^22)

> This submission proves two theorems: Theorem 1 (Part I, the finite-difference scheme) and Theorem 2 (Part II at
> the end, the split-download scheme), and nominates four direct sums of their native points (Part I §6).

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is Henzinger–Ragavan's two-server
> finite-difference construction with odd degree, one 4 KiB record per evaluation point, exactly as in the
> challenge's starter submission (same data structure, preprocessing, query and answer circuits, same exact
> counts), with one change: a cheaper **reconstruction circuit** (§4.4) that XORs the two servers' blocks for the
> same set `E` *before* masking with the predicate `π_E`, so each `E` is masked once instead of twice. This lowers
> `G_R` from `w·(4·V(m, r) − 3) + …` to `w·(3·V(m, r) − 2) + …`, i.e. about 25% of the client work `L`, with every
> other cost unchanged. Every cost below is exact for the circuits described. `costs.py` evaluates the cost theorem
> (§5) and lists the 34 native points of Theorem 1, the 2 native points of Theorem 2 and four nominated direct sums (§6),
> chosen for grid size `n = 10^22`.

Notation. `w = 32768` (one block). `C(a, b)` is a binomial coefficient, zero when `b < 0` or `b > a`.
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m−1}`. For `U ⊆ [m]`, `1_U ∈ {0,1}^m` is its indicator vector and
`int(x) = Σ_p x_p 2^p`. All arithmetic on bits is over F₂; ⊕ is XOR.

## 0. The theorem

**Theorem.** Let `m` and `D` be integers with `D` odd, `3 ≤ D ≤ m/2`, and put `r = (D−1)/2`. There is a
two-server PIR scheme for databases of `n0 = w·C(m, D)` bits, with perfect correctness and perfect one-server
privacy, whose circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `w·2^m` |
| `R_j` (read nodes) | `V(m, r)` |
| `B_j` (distinct blocks read) | `V(m, r)` |
| `U_j` (distinct stored bits used) | `w·V(m, r)` |
| `G_A,j` (answer gates) | `m` |
| `G_P,j` (preprocessing gates) | `w·Z(m, D)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `w·V(m, r)` |

and, for the client,

    G_Q = Q(m, D),
    G_R = Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1),

where

    Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m−p−1, t−1) · (2^p − V(p, D−t)),

and `Q(m, D)` is the number of gates of the query circuit of §4.3, an integer computed exactly by `costs.py`.
Hence the scored costs are

    W = w·V(m, r) + m,      S = w·2^m,      C = m + w·V(m, r),
    L = Q(m, D) + Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1),
    P = w·2^m + w·Z(m, D),

with error bounds ε_c = ε_p = 0 (perfect).

## 1. The scheme

**Index.** The index `i ∈ [n0]` arrives as `⌈log₂ n0⌉` binary wires. Its low 15 bits are the copy number
`c = i mod w`, and the remaining bits are the rank `s = ⌊i / w⌋ ∈ [C(m, D)]`. Because `w = 2^15`, both are wiring.
The rank names the `s`-th `D`-subset `S ⊆ [m]` in colex order, that is, the unique `S = {c_1 < … < c_D}` with
`s = Σ_{t=1..D} C(c_t, t)` (the combinatorial number system).

**Polynomials.** Write the database as `w` copies. Copy `c` has one coefficient `a^c_T = x_{w·rank(T) + c}` for
each `D`-subset `T ⊆ [m]`, and defines the homogeneous multilinear polynomial

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,    y ∈ {0,1}^m.

**Stored structure (both servers identical).** For every `y ∈ {0,1}^m`, block number `int(y)` holds the `w` bits
`f_0(y), …, f_{w−1}(y)`, bit `c` of the block being `f_c(y)`. So `S_j = w·2^m`, and every block is one record.

**Query.** The client computes the membership vector `v = 1_S` from `s`, draws `z` uniformly from `{0,1}^m`
(m fair coins), and sends `q_1 = z` to server 1 and `q_2 = z ⊕ v` to server 2. It keeps `v` and `c`.

**Answer.** Server `j` receives `q_j`. For each set `E ⊆ [m]` with `|E| ≤ r`, in a fixed public order (by size,
then lexicographically), it reads block `int(q_j ⊕ 1_E)` and sends it. The answer is these `V(m, r)` blocks in
order, `w·V(m, r)` bits.

**Reconstruction.** For every listed `E`, the client forms the predicate `π_E = [E ⊆ S]` and the bitwise XOR
`X_E = A_E ⊕ B_E` of the two servers' blocks for `E` (`A_E` from server 1, `B_E` from server 2). It XORs, bitwise
over the `w` positions, all `X_E` with `π_E = 1`, and outputs bit `c` of the result. This is the XOR of all blocks
(from both servers) whose `E` has `π_E = 1`, as in the starter scheme.

## 2. Correctness

Fix the database, the index (so `c` and `S`, `|S| = D`) and `z`.

**Lemma 1.** `⊕_{U ⊆ S} f_c(z ⊕ 1_U) = a^c_S`.

*Proof.* By linearity it suffices to treat one monomial `g(y) = Π_{p ∈ T} y_p` with `|T| = D`. If some
`p ∈ S \ T`, pair each `U ⊆ S` with `U △ {p}`: `g` does not depend on coordinate `p`, so the two terms are equal
and cancel. Otherwise `S ⊆ T`, and as `|S| = |T|`, `T = S`. Then the sum factors as
`Π_{p ∈ S} ((z_p ⊕ 0) ⊕ (z_p ⊕ 1)) = 1`. ∎

**Lemma 2.** The blocks the client XORs are exactly `f(z ⊕ 1_U)` for each `U ⊆ S`, each once.

*Proof.* From server 1, the block for `E` is `f(z ⊕ 1_E)`; with `E ⊆ S` this covers every `U ⊆ S` with
`|U| ≤ r`. From server 2, the block for `E` is `f(z ⊕ 1_S ⊕ 1_E)`; with `E ⊆ S` this is `f(z ⊕ 1_{S \ E})` and
covers every `U = S \ E` with `|U| = D − |E| ≥ D − r = r + 1`. Since `D = 2r + 1`, every `U ⊆ S` has exactly one
of `|U| ≤ r` and `|U| ≥ r + 1`. Different `E` on the same server give different `U`. ∎

Bit `c` of the XOR is therefore `a^c_S = x_i`, for every database, index and coin string: correctness is perfect.

## 3. Privacy

Server `j`'s view is its structure `DS_j`, which is a fixed function of the database, and the query `q_j`. The
blocks it reads and the answer it sends are deterministic functions of these two, and servers use no coins.
`q_1 = z` is uniform on `{0,1}^m`, and for every fixed `v`, `q_2 = z ⊕ v` is uniform too. So for every database
and every two indices, each server's complete view has exactly the same distribution: privacy is perfect.

## 4. Circuits and exact gate counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3).
Every circuit below folds constants, removes unreachable gates, and uses one uniform structural construction across all `(m, D)` (no size-capped pruning). Section 4.3 states plainly which `(m, D)` have been exhaustively verified to contain zero single-gate restricted-ODC removable gates (`{0, 1, a, ¬a, b, ¬b}` and absorbable `NOT`s) and which larger instances are covered by construction plus witness-targeted sampling.

### 4.1 Preprocessing: `G_P,j = w·Z(m, D)`

Per copy, start from `F(y) = a_y` when `|y| = D` (an input wire) and `F(y) = 0` otherwise (a constant). For
`p = 0, …, m−1` in turn, and every `y` with `y_p = 1`, replace `F(y)` by `F(y) ⊕ F(y ⊕ e_p)`. This is the subset
zeta transform; at the end `F(y) = ⊕_{T ⊆ y, |T| = D} a_T = f(y)`.

A step charges a gate exactly when both inputs are non-constant; otherwise the XOR is a wire or a constant.
Before step `p`, `F(y)` is the XOR of `a_T` over the `D`-sets `T` that agree with `y` on coordinates `p, …, m−1` and
lie inside `y` below `p`. So `F(y)` is non-constant iff, with `t = |y ∩ {p, …, m−1}|` and `a = |y ∩ {0, …, p−1}|`,
`t ≤ D` and `a ≥ D − t`. Step `p` combines `y` (with `y_p = 1`, upper weight `t ≥ 1`) and `y ⊕ e_p` (upper weight
`t − 1`, same lower part). Both are non-constant iff `t ≤ D` and `a ≥ D − t + 1`. Counting the upper part
(`y_p = 1` and `t − 1` more of the `m − p − 1` coordinates above `p`) and the lower parts of weight at least
`D − t + 1` gives `Z(m, D)` charged gates per copy. Their input pairs are distinct, so no two gates merge. The
`w` copies are independent, giving `w·Z(m, D)`. Every output is written to the structure (`S_j` bits), and every
block can be read (any `y` is a possible `q_j ⊕ 1_E`), so no stored bit is padding.

### 4.2 Answer: `G_A,j = m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`

The read for `E` uses the address `int(q_j ⊕ 1_E)`, whose bits are `q_{j,p}` for `p ∉ E` and `¬q_{j,p}` for
`p ∈ E`, with constant base 0. The circuit computes `¬q_{j,p}` once for each `p` and reuses it, so it uses `m` NOT
gates; every coordinate lies in some `E` because `r ≥ 1`. There are `V(m, r)` read nodes. Their addresses are
distinct for every `q_j`, giving `B_j = V(m, r)`. Every bit of every block read is an answer output, giving
`U_j = w·V(m, r)`. The answer is the concatenation of the read outputs, which is wiring.

### 4.3 Query: `G_Q = Q(m, D)`

The circuit takes the rank `s` (`b = ⌈log₂ C(m, D)⌉` wires) and outputs `v = 1_S` and `q_2 = z ⊕ v`.

- **Unranking (uniform structural construction for all `(m, D)`).** Keep physical state flags `τ_1, …, τ_D`
  only for the non-zero remaining counts `t ∈ {1, …, D}` (initially `τ_D = 1`; the absorbing done state `t = 0`
  emits no gate and is tracked only at compile time) and a residual bus `s` on `b = ⌈log₂ C(m, D)⌉` wires.
  All internal wires are tracked as signed literals `(wire, polarity)` so every internal negation is absorbed into
  the 4-bit truth table of its consuming two-input gate (and outputs `v_p` are emitted non-negated, producing zero
  absorbable standalone NOT gates). At compile time the builder maintains, for each reachable *true* remaining
  count `t* ∈ {0, 1, …, D}`:
  - a union `I_{t*}` of closed integer intervals (merged via `merge_iv_c`, collapsing to the enclosing hull
    `[(res[0][0], res[-1][1])]` whenever `len(res) > IV_CAP = 8`, i.e., at least nine disjoint merged intervals;
    block splits via `split_blocks_c` over `width`-bit blocks collapse soundly to the enclosing block hull
    `[(k << width, ((ke + 1) << width) - 1)]` whenever the first and last block indices `k = a >> width`,
    `ke = b >> width` satisfy `ke − k > BLOCK_CAP = 4`, i.e., at least six blocks),
  - a set `P_{t*}` of bit indices `j` where a Rule-4b shift `+2^j` may currently be pending, and
  - an optional flag `msb_only[t*] = (w_{t*} − 1, C(p, t*))` recording when `t*` was entered solely via a 1-step
    Rule-4b shift that placed `[r* ≥ C(p, t*)]` directly on wire `s_{w_{t*} − 1}`.

  At each step `p = m − 1` down to `0`, the builder executes five uniform structural rules:
  - **Per-step bus trim.** Truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if the maximum is `1`),
    and replace each `I_{t*}` (`t* ∈ {0} ∪ T`) by `I_{t*} mod 2^{b_p}`.
  - **Per-state comparison and Rule 3 (cap-prefix carry folding).** For each active `t ∈ T` (`t ≥ 1`):
    - If `C(p, t) = 0` (`p < t`), set `ι_t = τ_t`.
    - If `C(p, t) ≥ C(p + 1, t)`, element `p` is never taken at state `t`.
    - Otherwise let `w_t = min(b_p, ⌈log₂ C(p + 1, t)⌉)` and `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`),
      and form the ripple carry chain of `s[:w_t] + (2^{w_t + 1} − C(p, t))`: `c_0 = 0`, `c_{j+1} = s_j ∨ c_j` if
      `k_j = 1` else `s_j ∧ c_j`, where `k_j` is bit `j` of `2^{w_t + 1} − C(p, t)`.
      - *Rule 3 (cap-prefix carry folding):* For `j ≥ r_t`, `c_{j+1}` feeds only `c_{w_t}`. If
        `msb_only[t] = (w_t − 1, C(p, t))`, omit all carry gates for `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`.
        Otherwise, whenever `j ≥ r_t`, `P_t = ∅` (no pending Rule-4b shift), `k_j = 1`, bit `j` of `C(p, t)` is `0`,
        and `(C(p, t) & ¬(2^{j+1} − 1)) | 2^j ≥ C(p + 1, t)`, omit the OR gate (`c_{j+1} = c_j`) and set bit `j` in
        `M_skip`.
  - **Rule 5 (sound guard omission and `p ≤ 4` stay folding).**
    - *State-guard omission:* Set `ι_t = c_{w_t}` (omitting `τ_t`) iff for every other reachable true state
      `t' ∈ dom(I) \ {t}` (explicitly including `t' = 0` whenever `0 ∈ dom(I)`), either:
      (a) `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < C(p, t)` (or `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}` when
          `msb_only[t]` holds), or
      (b) `t = 1`, `t' ≥ 1`, and either `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`).
      Otherwise set `ι_t = τ_t ∧ c_{w_t}`.
    - *Membership and state update:* Set `v_p = ∨_{t ∈ T} ι_t`. Update each `t ∈ {1, …, D}` reachable at `p − 1` by
      `τ'_t = stay_t ∨ ι_{t+1}` where normally `stay_t = τ_t ∧ ¬ι_t` (no `τ_0` wire is built). When `t = 1`,
      `0 ∉ dom(I)`, and `p ≤ 4` (which, since `D ≥ 3` is odd and `m ≥ 2D ⇒ m − D ≥ D`, holds iff
      `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), set `stay_1 = ¬ι_1` and mark `r5b_fired = True` (omitting `∨ ι_2`
      when `ι_1` was guarded by `τ_1`, and omitting `∨ ι_2` at `p = 1` whenever `r5b_fired = True`).
  - **Rules 1, 2, and 4 (carry-delta residual update).** Truncate `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉`.
    - *Rule 1 (skip `t = 1`):* State `t = 1` transitions to `t* = 0`, which never reads `s` again; emit zero
      residual-update gates for `t = 1`.
    - *Rule 2 (no high-bit clearing):* For each `t ≥ 2` with a comparison above, update only bits
      `j < min(b_{p−1}, w_t, r_t)`.
    - *Rule 4 (multi-step carry-delta / MSB observability folding):* Normally bit `j < r_t` updates as
      `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))` (one gate for `ι_t ∧ ¬c_j` when `k_j = 1`). Rule 4b is eligible at
      `(p, t, j)` only when every pending shift `j_1 ∈ P_t` satisfies either `(j_1 ≥ r_t ∧ j < j_1)` (the old shift
      `j_1` is strictly above bit `j` and dropped by the `r_t`-bit window at the end of step `p`) or
      `(j_1 = j ∧ k_j = 1)` (same bit `j` with `flip_j = 0`, which preserves the single `+2^j` shift without
      stacking). When eligible, `c_j ≠ 0`, and `low = C(p, t) mod 2^j > 0`, let
      `s_min = (C(p, t) & ¬(2^j − 1)) + 2^j`. (Note `j < r_t ⇒ 2^j < C(p, t − 1)`, so `s_min < C(p + 1, t)` always;
      and for any `j ≤ r_t − 2`, `s_min + 2^j < C(p, t) + 2^{j+1} ≤ C(p, t) + 2^{r_t − 1} < C(p, t) + C(p, t − 1) =
      C(p + 1, t)`, so ONLY `j = r_t − 1` can ever satisfy `s_min + 2^j ≥ C(p + 1, t)` — which together with the
      eligibility guard structurally enforces `|P_t| ≤ 1` for all `(m, D)`.) When `s_min + 2^j ≥ C(p + 1, t)`,
      `c_j = 0` occurs on `[C(p, t), C(p + 1, t))` only on the single block `[s_min, min(C(p + 1, t) − 1, s_min + low − 1)]`,
      whose true residual `y = s − C(p, t)` lies in `[y_min, y_max]` with `y_min = s_min − C(p, t)` and
      `y_max = min(C(p + 1, t) − 1, s_min + low − 1) − C(p, t)`. Require `y_max < 2^j` and test the forced-take chain
      `(p − k, t − k)` for `k = 1, 2, …` (updating `y_min ← y_min − C(p − k, t − k)`, `y_max ← y_max − C(p − k, t − k)`
      after each step): if at every step `y_min ≥ C(p − k, t − k)` and `y_max < 2^j` until `t − k = 1` or
      `⌈log₂ C(p − k, t − k − 1)⌉ ≤ j` (bit `j` dropped), replace `ι_t ∧ (c_j ⊕ k_j)` with `ι_t` when `k_j = 0`
      (`s_j ← s_j ⊕ ι_t`, 1 gate) and with `0` when `k_j = 1` (0 gates).
- **Whole-range simulation invariant and proof of correctness for all odd `D` (`3 ≤ D ≤ m/2`).**
  For any valid input rank `s_0 ∈ [0, C(m, D))`, let `S ⊆ [m]` be the `s_0`-th `D`-subset in colex order, and at the
  start of step `p` let `(t*, r*)` be the *exact mathematical greedy state*: `t* = |S ∩ {0, …, p}| ∈ {0, …, D}` and
  `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`. Let `s_bus = int(s[:b_p])` be the integer on the physical bus.
  We prove by downward induction on `p = m − 1, …, 0` that every valid input satisfies:
  - **(I1 — State flags):** For every `t ∈ T` with `t ≥ 2`, `τ_t = [t* = t]`. For `1 ∈ T`: if `r5b_fired = False`
    (which holds at every step for all `(m, D) ∉ {(6, 3), (7, 3)}`, and for `p ≥ m − D` on `(6, 3)` and `(7, 3)`),
    `τ_1 = [t* = 1]`; if `r5b_fired = True` (which occurs only for `(m, D) ∈ {(6, 3), (7, 3)}` at steps `p < m − D`,
    i.e., `p ≤ 3`), `τ_1 = 1` when `t* = 1`, `τ_1 = 0` when `t* = 0`, and when `t* ≥ 2`, `τ_1 ∈ {0, 1}` with
    `τ_1 = 1` guaranteed whenever `r* < p`.
  - **(I2 — Residual and pending shift):** If `t* ≥ 1`, then `s_bus mod 2^{w_{t*}} = r* + δ`, where either `δ = 0`,
    or `δ = 2^j` with `j ∈ P_{t*}`, `j < w_{t*}`, and `(p, t*, r*, j)` satisfies the forced-take chain contract
    (`C(p − k, t* − k) ≤ r*_k < 2^j` until `t* − k = 1` or `r_{t* − k} ≤ j`). Moreover, if
    `msb_only[t*] = (w_{t*} − 1, C(p, t*))`, then `s_{w_{t*} − 1} = [r* ≥ C(p, t*)]`.
  - **(I3 — Sound true-state bus inclusion):** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}` (indexed by the *true* state `t*`,
    never by a spurious flag).

  *Proof of induction.*
  - *Base (`p = m − 1`):* `t* = D`, `r* = s_0 ∈ [0, C(m, D))`, `τ_D = 1`, `s_bus = s_0 ∈ I_D = {[0, C(m, D) − 1]}`,
    `δ = 0`, `P_D = ∅`, `r5b_fired = False`. Thus (I1)–(I3) hold.
  - *Step `p` comparisons:* If `t* ≥ 1`, `c_{w_{t*}} = [r* ≥ C(p, t*)]`: when `msb_only[t*]` holds this is (I2);
    when `δ = 0`, `r* < C(p + 1, t*)` so every Rule-3 skipped bit `j ≥ r_{t*}` has `r*_j = 0` on the boundary prefix
    above `j`, leaving `c_{w_{t*}}` exact; when `δ = 2^j` (`P_{t*} ≠ ∅`), Rule 3 is disabled (`M_skip = 0`) and (I2)
    guarantees `C(p, t*) ≤ r* < 2^j`, so `s_lo = r* + 2^j ≥ r* ≥ C(p, t*)` (giving `c_{w_{t*}} = 1`) and agrees with
    `r*` on all bits `< j` (giving identical carries `c_0, …, c_{j−1}` and identical low-`j` difference bits).
  - *Step `p` guard omission:* For every active `t ≠ t*`, (I3) ensures `s_bus ∈ I_{t*}`. Under clause (a),
    `s_bus mod 2^{w_t} ∈ I_{t*} mod 2^{w_t}` has masked value `< C(p, t)` (or `< 2^{w_t − 1}` under `msb_only[t]`),
    forcing `c_{w_t} = 0` and hence `ι_t = 0 = τ_t ∧ c_{w_t}`. Under clause (b) (`t = 1`, `t* ≥ 1`), whenever
    `c_{w_1} = 1` we have `s_bus mod 2^{w_{t*}} ≥ s_bus mod 2^{w_1} ≥ C(p, 1) ≥ C(p, t*)`, so `ι_{t*} = 1` already
    sets `v_p = 1`; `t = 1` does not modify `s` (Rule 1), no `τ_0` wire exists, and `stay_1 = τ_1 ∧ ¬ι_1` is still
    `0` when `τ_1 = 0` (while if `r5b_fired`, `p ≤ 3` and `C(q, t') ≤ C(q, 1) = q` for every `q ≤ 3, t' ≥ 2`, so any
    `τ_1 = 1` during `t* ≥ 2` can fire `ι_1 = 1` only when `ι_{t*} = 1` already fires). Thus `v_p = [t* ≥ 1 ∧ r* ≥ C(p, t*)] = [p ∈ S]`,
    and for every `t ≥ 2`, `ι_t = [t* = t ∧ r* ≥ C(p, t)]` is exact!
  - *Preservation to `p − 1`:*
    - *(I1):* Exactness of `ι_t` for `t ≥ 2` immediately yields `τ'_t = [t*' = t]` for all `t ≥ 2`. For `t = 1`,
      when `r5b_fired = False` and Rule 5b does not fire, `ι_1` is `1` on `t* = 1` iff `r* ≥ C(p, 1)` and `τ_1 = 0`
      on `t* ≠ 1`, so `τ'_1 = [t*' = 1]`.
      - When Rule 5b fires (`0 ∉ dom(I)`, `p ≤ 4`, i.e., `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), `stay_1 = ¬ι_1`
        yields `τ'_1 = 1` on `t*' = 1` (`t* = 1, ι_1 = 0` or `t* = 2, ι_2 = 1`), `τ'_1 = 0` on `t*' = 0` (`t* = 1,
        ι_1 = 1, ι_2 = 0`), and on `t*' ≥ 2`: if `ι_1` is guarded (`(7, 3)` at `p = 4`), `t* ≥ 2 ⇒ τ_1 = 0 ⇒ ι_1 = 0
        ⇒ stay_1 = ¬ι_1 = 1` (which also makes `∨ ι_2` redundant since `ι_2 = 1 ⇒ t* = 2 ⇒ stay_1 = 1`); if `ι_1` is
        unguarded (`(6, 3)` at `p = 3`), any `t*' ≥ 2` with `r*' < p − 1 = 2` had either `t* = t*' ≥ 2, r* = r*' < 2 < 3 = C(3, 1)`
        or `t* = 3, r* = r*' + C(3, 3) = r*' + 1 < 3 = C(3, 1)`, so in both cases `s_bus mod 2^{w_1} = r* < 3` (since
        `δ = 0` at `p = 3` on `(6, 3)`), giving `ι_1 = 0` and hence `τ'_1 = stay_1 = 1`.
      - At subsequent steps `p ≤ 3` with `r5b_fired = True` (i.e., `p ∈ {2, 1}` on `(6, 3)` and `p ∈ {3, 2, 1}` on
        `(7, 3)`), whenever `t*' ≥ 2` and `r*' < p − 1`: either `t* = t*' ≥ 2` stayed with `r* = r*' < p − 1 < p`
        (so by the induction hypothesis `τ_1 = 1`, and `s_bus mod 2^{w_1} = r* < p = C(p, 1)` gives `ι_1 = 0`), or
        `t* = t*' + 1 ≥ 3` took `p` (`C(p, t*) = 1` on `p = 3, t* = 3`, the only reachable case) with
        `r* = r*' + 1 < (p − 1) + 1 = p` (so again by the induction hypothesis `τ_1 = 1` and `ι_1 = 0`), yielding
        `τ'_1 = stay_1 = τ_1 ∧ ¬ι_1 = 1`. In particular, at `p = 1`, `t* = 2` implies `r* ∈ [0, C(2, 2)) = {0}`, so
        `r* = 0 < 1 = p` gives `τ_1 = 1` by (I1), and by (I2) the bus LSB satisfies `s_bus[0] = (r* + δ) mod 2 = 0`
        (since `C(1, 2) = 0` and `w_2 = 0`, no shift is active at `p = 1`), giving `ι_1 = τ_1 ∧ s_bus[0] = 0` and
        hence `stay_1 = τ_1 ∧ ¬ι_1 = 1`, making `∨ ι_2` redundant (`stay_1 ∨ ι_2 = stay_1`). (Both `(6, 3)` and `(7, 3)`
        are also verified exhaustively over all ranks and masks, and mechanically for the strengthened (I1), inside
        `costs.small_case_test()`.)
    - *(I2):* Only `ι_{t*}` (when `t* ≥ 2`) can fire among `t ≥ 2`, so `s` is unchanged on `t* ≤ 1` or on non-takes
      (`r* < C(p, t*)`, which by (I2) forces `δ = 0`). When `t* ≥ 2` takes `p`, bits `j < r_{t*}` receive
      `((r* + δ) − C(p, t*)) mod 2^{r_{t*}}` plus `+2^j` if Rule 4b folds bit `j` on `c_j = 0`; any shift bit `≥ r_{t*}`
      is dropped by the `r_{t*}`-bit window, any shift bit `< r_{t*}` is recorded in `P'_{t* − 1}` and continues the
      verified forced-take chain, and if `t*' = t* − 1` is entered exclusively via `j = r_{t*} − 1` with `P_{t*} = ∅`
      and `s_min − C(p, t*) = C(p − 1, t*')`, every `r*' ≥ C(p − 1, t*')` has `s'_{r_{t*} − 1} = 1` and every
      `r*' < C(p − 1, t*')` has `s'_{r_{t*} − 1} = 0`, establishing `msb_only[t*']`.
    - *(I3):* Each true transition into `t*'` is soundly mapped into `I'_{t*'}`: `t* = 0` stays or receives
      `t* = 1` taking `p` (`s_bus mod 2^{w_1} = p`); `t* = t` staying has `δ = 0` and `s_bus mod 2^{w_t} < C(p, t)`;
      `t* = t + 1` taking `p` has `s_bus mod 2^{w_{t+1}} ∈ [C(p, t + 1), C(p + 1, t + 1) − 1]` (or up to
      `2^{w_{t+1}} − 1` when `P_{t+1} ≠ ∅`), subtracts `C(p, t + 1)` mod `2^{r_{t+1}}` while preserving bits `≥ r_{t+1}`,
      and includes `+2^{sj}` for every `sj ∈ P'_{t*'}`. Because `split_blocks_c` (enclosing block hull whenever
      first and last block indices `k, ke` satisfy `ke − k > 4`, i.e., at least six blocks) and `merge_iv_c`
      (enclosing hull whenever `len(res) > 8`, i.e., at least nine disjoint merged intervals) are monotone
      over-approximations and step `p − 1` reduces mod `2^{b_{p−1}}`, `s'_bus ∈ I'_{t*'}` holds universally. ∎
- **Query.** `q_2 = z ⊕ v`, one XOR (or XNOR if a primary output `v_p` is emitted as a negated wire) per coordinate.

The gate builder (`Circuit.gate`) folds constant inputs, single-argument truth tables, equal inputs `f(x, x)`, and
complementary inputs `f(x, ¬x)` / `f(¬x, x)` to the resulting constant, wire, or NOT (cancelling double negations
`¬(¬x) = x`), canonicalizes argument order, and merges identical gates. `Q(m, D)` is the number of gates that feed an
output, and `costs.py` computes it by building this circuit (`build_query`) via one uniform code path at every `(m, D)`.
The construction is deterministic, so `Q` is a fixed integer for each `(m, D)`; it is a procedure-defined count
(rules §3, §8).

**Restricted-ODC verification scope (exhaustive vs. construction).** The query circuit is the starter's,
unchanged (byte-identical `build_unrank`, `build_query`, `Circuit`), so every statement below concerns the same
code at this submission's listed points.
- *Exhaustively verified `0` removable gates (`{0, 1, a, ¬a, b, ¬b}` and absorbable `NOT`s), using the shipped
  scanner `checkers/odc_scan.py` (`scan_query_odc`, every rank `s < C(m, D)` and every coin assignment):* the 10
  listed instances `(6, 3)`, `(7, 3)`, `(8, 3)`, `(10, 5)`, `(11, 5)`, `(12, 5)`, `(14, 7)`, `(16, 7)`, `(18, 9)`
  (`C(18, 9) = 48,620`) and `(22, 11)` (`C(22, 11) = 705,432` ranks, 202 s), plus all 10 exhaustive small cases.
- *Covered by the uniform structural construction:* the remaining 24 listed instances (`C(m, D) ≥ 5.38·10^11`),
  exactly as for the starter's own large instances (e.g. its headline `(66, 21)`, which is also listed here). No
  all-`(m, D)` analytic proof is claimed that rules out an isolated multi-step arithmetic coincidence at an
  unverified size; the construction rules and their soundness proof are the starter's.

**Exact `Q(m, D)` values for the 34 listed points:**

| `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` |
|---|---:|---|---:|---|---:|---|---:|
| (6, 3) | 50 | (7, 3) | 71 | (8, 3) | 109 | (10, 5) | 256 |
| (11, 5) | 311 | (12, 5) | 388 | (14, 7) | 631 | (16, 7) | 916 |
| (18, 9) | 1,395 | (22, 11) | 2,530 | (42, 21) | 17,863 | (46, 23) | 23,373 |
| (50, 25) | 30,142 | (54, 27) | 37,951 | (55, 27) | 39,632 | (56, 25) | 42,492 |
| (56, 27) | 42,162 | (57, 27) | 44,639 | (58, 27) | 47,149 | (59, 23) | 48,295 |
| (59, 25) | 49,681 | (59, 27) | 49,622 | (60, 23) | 50,557 | (60, 25) | 52,206 |
| (61, 25) | 54,669 | (61, 27) | 55,311 | (62, 23) | 54,980 | (63, 23) | 57,164 |
| (64, 23) | 59,540 | (64, 25) | 62,370 | (65, 21) | 57,889 | (66, 21) | 59,931 |
| (66, 23) | 64,171 | (67, 21) | 61,912 |  |  |  |  |

**Exhaustive small-case, invariant, and branch-coverage test (rules §8.5).** `costs.small_case_test()`
exhaustively verifies all **10** cases in `SMALL_CASES` on **every** valid rank `s ∈ [0, C(m, D))` and **every**
mask `z ∈ {0, 1}^m` (2,058,670,336 exhaustive output-wire checks in ~4.5 s via chunked bit-slicing), and
mechanically verifies the simulation invariant (I1)–(I3) (`check_unrank_invariant`) at every step `p = m − 1, …, 0`
and every valid rank `s ∈ [0, C(m, D))` (covering `(6, 3, 3)` within the exhaustive `(6, 3)` sweep, where at `p = 2`
`T = {2: 1, 1: 0, 3: 0}`, no `τ_0` wire exists, and `s_bus = 2 ∈ I_2 = {[0, 3]}`).

**Construction-branch coverage relationship (`SMALL_CASES` vs. listed `PARAMS`):**
- *Rule-level tags:* The 21 firing `_hit(tag)` tags in `build_unrank` and its interval helpers mark every
  **rule-level** construction decision: `block_hull_collapse`, `carry_kb0`, `carry_kb1`, `const_zero`,
  `iv_hull_collapse`, `rule1_skip_t1`, `rule2_trim_rem_w`, `rule3_cap_prefix_skip`, `rule3_only_msb_ge`,
  `rule4_normal_kb0`, `rule4_normal_kb1`, `rule4b_1step_kb0`, `rule4b_1step_kb1`, `rule4b_multistep_kb1`,
  `rule4b_pend_skip`, `rule5_guarded`, `rule5_t1_dom`, `rule5_unguarded`, `rule5b_final_p1`, `rule5b_skip_or_above`,
  and `rule5b_stay1`. (The formatted tag at `costs.py` Rule 4b can also synthesize a 22nd string,
  `rule4b_multistep_kb0`, which never fires in `SMALL_CASES` or any listed `PARAMS`.)
- *Line- and instruction-level backing (covering low-level gate simplification too):* Low-level gate simplification
  and helper internals that are not individually tagged — including `lgate` constant/equal-input folds,
  single-argument tables, and polarity choices, `Circuit.gate` canonicalization/deduplication, output negation,
  `_check_multistep_r4b` returns, and `r4b_msb_only` setup — are backed independently by both source-line coverage
  and Python bytecode instruction-level coverage (`sys.settrace` with `f_trace_opcodes = True`, recording
  `(co_qualname, f_lasti, f_lineno)` across every `costs.py` function run during `build_unrank` and `build_query`,
  including `lgate` and `Circuit.gate`):
  - *Source lines (`sys.settrace` line events over every `costs.py` function run during `build_unrank`):* **322**
    distinct `(function, line)` pairs executed by the 10 exhaustive `SMALL_CASES` alone vs. **322** executed by
    all 34 listed `PARAMS` (**0** missing lines); during full `build_query`, **332** vs. **332** (**0** missing).
  - *Bytecode instructions (`sys.settrace` `f_lasti` across all `costs.py` functions):* during `build_unrank`,
    **2,664** distinct instructions executed by `SMALL_CASES` vs. **2,664** executed by all 34 listed `PARAMS`
    (**0** missing instructions); during full `build_query`, **2,771** vs. **2,771** (**0** missing instructions).
    (The four admitted-but-unlisted instances `(26,13)`, `(30,15)`, `(34,17)`, `(38,19)` would each add two
    instructions outside this set, which is why they are not listed.)
- *Executable subset assertion:* `costs.branch_coverage_report(SMALL_CASES, PARAMS)` — invoked and asserted inside
  `costs.small_case_test()` — verifies mechanically that the set of rule-level tags fired by all 34 listed
  `PARAMS` is a subset of the set fired by the 10 exhaustive `SMALL_CASES` alone (`missing == []`).

| Exhaustive `(m, D)` | `C(m, D)` | Masks `2^m` | Output checks | New construction branches covered |
|---|---:|---:|---:|---|
| `(6, 3)` | 20 | 64 | 15,360 | `const_zero`, `carry_kb0/1`, `rule3_only_msb_ge`, Rules 1 & 2, `rule4_normal_kb0/1`, `rule4b_1step_kb0/1`, `rule5_guarded/unguarded/t1_dom`, `rule5b_stay1` & `rule5b_final_p1` |
| `(7, 3)` | 35 | 128 | 62,720 | `rule5b_skip_or_above` (`ι_1` guarded at `p=4`) |
| `(8, 3)` | 56 | 256 | 229,376 | `rule3_cap_prefix_skip` (`M_skip`) |
| `(9, 3), (10, 3), (10, 5), (11, 3), (11, 5)` | 84..462 | 512..2,048 | 36,642,816 | All remaining odd `D` with `6 ≤ m ≤ 11` |
| `(14, 7)` | 3,432 | 16,384 | 1,574,436,864 | `rule4b_multistep_kb1` (`p=7, t=7` & `p=6, t=6`, `j=2`) and `rule4b_pend_skip` |
| `(15, 3)` | 455 | 32,768 | 447,283,200 | `merge_iv_c` interval hull collapse (`len(res) > 8`, at least nine disjoint intervals) and `split_blocks_c` block hull collapse (first and last block indices `k, ke` with `ke − k > 4`, at least six blocks) |

**Per-branch coverage report (`costs.branch_coverage_report()`, asserted inside `small_case_test()`):**

| Construction branch | Exhaustive firings (`SMALL_CASES`) | Listed `PARAMS` firings (34 pts) | Exhaustive `(m, D)` cases firing it |
|---|---:|---:|---|
| `block_hull_collapse` | 8 | 16,657 | `(15,3)`×8 |
| `carry_kb0` | 523 | 244,735 | `(6,3)`×8, `(7,3)`×16, `(8,3)`×22, … (all 10) |
| `carry_kb1` | 536 | 230,492 | `(6,3)`×15, `(7,3)`×22, `(8,3)`×29, … (all 10) |
| `const_zero` | 38 | 642 | `(6,3)`×3, `(7,3)`×3, `(8,3)`×3, … (all 10) |
| `iv_hull_collapse` | 1 | 274 | `(15,3)`×1 |
| `rule1_skip_t1` | 63 | 892 | `(6,3)`×3, `(7,3)`×4, `(8,3)`×5, … (all 10) |
| `rule2_trim_rem_w` | 176 | 19,478 | `(6,3)`×6, `(7,3)`×8, `(8,3)`×10, … (all 10) |
| `rule3_cap_prefix_skip` | 18 | 2,763 | `(8,3)`×1, `(9,3)`×1, `(10,3)`×1, … (8 cases) |
| `rule3_only_msb_ge` | 1 | 1 | `(6,3)`×1 |
| `rule4_normal_kb0` | 346 | 229,820 | `(6,3)`×5, `(7,3)`×8, `(8,3)`×11, … (all 10) |
| `rule4_normal_kb1` | 335 | 213,831 | `(6,3)`×7, `(7,3)`×11, `(8,3)`×16, … (all 10) |
| `rule4b_1step_kb0` | 13 | 1,342 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1, … (all 10) |
| `rule4b_1step_kb1` | 15 | 1,653 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1, … (all 10) |
| `rule4b_multistep_kb1` | 2 | 914 | `(14,7)`×2 |
| `rule4b_pend_skip` | 4 | 6,832 | `(14,7)`×4 |
| `rule5_guarded` | 222 | 20,331 | `(6,3)`×7, `(7,3)`×10, `(8,3)`×13, … (all 10) |
| `rule5_t1_dom` | 12 | 10 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2, … (6 cases) |
| `rule5_unguarded` | 17 | 39 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2, … (all 10) |
| `rule5b_final_p1` | 2 | 2 | `(6,3)`×1, `(7,3)`×1 |
| `rule5b_skip_or_above` | 1 | 1 | `(7,3)`×1 |
| `rule5b_stay1` | 2 | 2 | `(6,3)`×1, `(7,3)`×1 |

In addition, `small_case_test()` runs supplementary functional checks on `REGIME_CASES` (9 larger instances
including all six `10^9`/`10^{16}`/`10^{24}` launch points; 205 to 239 deduplicated deterministic `(s, z)` inputs
per case, +143,832 output-wire checks → 2,058,814,168 total in ~8–11 s); **no** §8.5 branch coverage is claimed
from `REGIME_CASES`.

**Whole-protocol test of the reconstruction circuit (`costs.protocol_test()`, separate initial run, ~30 s).**
`build_reconstruct(m, D, w)` builds the §4.4 circuit for a block width `w` (a power of two) with the same
structure as at `w = 32768`. `protocol_test` asserts its gate count equals `Σ_{s=2..r} C(m, s) + w·(3V − 2) +
3(w − 1)` (`GR_formula`) for `(m, D, w) ∈ {(6,3,1), (6,3,2), (6,3,4), (7,3,2), (8,3,2), (10,5,1), (9,3,8), (11,5,4),
(14,7,2)}`, and for the first six runs the whole protocol bit-sliced over **every** rank, every mask `z` and every
copy number: preprocessing by the subset zeta transform, the counted query circuit, the reads `int(q_j ⊕ 1_E)`
in ball order, and the counted reconstruction circuit, checking the output equals `x_i` for the all-zero,
all-one and pseudo-random databases (444,416 executions). The closed form of `G_R` (§4.4) is what is used at the
listed points; this test is supplementary.

### 4.4 Reconstruction: `G_R` (pair-XOR client)

The circuit's inputs are the client state `v = 1_S` (`m` wires, output by the query circuit), the copy number `c`
(15 index wires, wiring), and the two answers: `A_E` (server 1) and `B_E` (server 2), `w` bits each, for the
`V(m, r)` sets `E` in the public ball order.

- **Predicates.** `π_∅ = 1` (no wire), and `π_{{p}} = v_p` is a wire. For `|E| ≥ 2`, `π_E = π_{E \ {max E}} ∧ v_{max E}`
  is one AND: `Σ_{s=2..r} C(m, s)` gates.
- **Pair XOR.** For every `E` and every position `u < w`: `X_E[u] = A_E[u] ⊕ B_E[u]`: `w·V(m, r)` gates.
- **Masks.** For every `E ≠ ∅` and every `u`: `Y_E[u] = π_E ∧ X_E[u]`; `Y_∅ = X_∅`: `w·(V(m, r) − 1)` gates.
- **Accumulation.** XOR the `V(m, r)` vectors `Y_E` bitwise in ball order (a chain): `w·(V(m, r) − 1)` gates.
- **Selection.** Output bit `c` of the accumulated vector with a tree of `w − 1` two-way multiplexers
  `a ⊕ (sel ∧ (a ⊕ b))`, 3 gates each, on the 15 wires of `c` (LSB first, pairs `(2t, 2t+1)` at each level):
  `3·(w − 1)`.

Total: `G_R = Σ_{s=2..r} C(m, s) + w·V + 2·w·(V − 1) + 3·(w − 1) = Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1)`.

*Exactness.* No gate has a constant input (`π_∅` is never materialised; `Y_∅ = X_∅` is wiring), no gate has two
equal or complementary inputs (there are no NOT gates; `A_E[u]`, `B_E[u]` are distinct answer wires; `π_E` and
`X_E[u]` are different wires), every gate's truth table depends on both inputs, and all input pairs differ (each
`X_E[u]` has its own pair of answer wires, each `Y_E[u]` its own `X_E[u]`, each accumulation gate a new partial
sum, each predicate a distinct set `E`), so the builder neither folds nor merges any gate. Every gate feeds the
output: predicates feed masks (every `E` with `|E| ≥ 2` is listed, and its prefix sets are listed too), every
`X_E`, `Y_E` and partial sum feeds the accumulation chain, and the chain feeds the multiplexer tree.

*Correctness of the change.* Since `π_E ∧ (A_E ⊕ B_E) = (π_E ∧ A_E) ⊕ (π_E ∧ B_E)`, the accumulated vector equals
the XOR of all blocks of both servers with `π_E = 1`, which by Lemmas 1 and 2 (§2) has bit `c` equal to
`a^c_S = x_i`.

*No padding (§5 kind 3).* Fix a copy number `c = u`. Write `T[u] = ⊕_E Y_E[u]` for bit `u` of the accumulated
vector; by correctness `T[u] = a^u_S = x_{w·s+u}`. Three facts about valid executions (index, coins `z`, database):

- (F1) For `S ⊇ E` or `S ⊉ E` alike, `X_E[u]` takes both values: the all-zero database gives `0`; with `z = 1_{[m]} ⊕ 1_E`
  (so `q_1 ⊕ 1_E` is the all-ones point) and the database whose only non-zero coefficient is `a^u_S = 1`,
  `A_E[u] = f_u(1_{[m]}) = 1` and `B_E[u] = f_u(1_{[m]} ⊕ 1_S) = 0` (the point misses `S`), so `X_E[u] = 1`.
  Symmetrically, with `z = 1_{[m]} ⊕ 1_S ⊕ 1_E` the same database gives `A_E[u] = 0`, `B_E[u] = 1`.
- (F2) With `z = 1_S` and the database whose only non-zero coefficient is `a^u_S = 1`: `A_E[u] = [S ⊆ 1_S ⊕ 1_E] =
  [E ∩ S = ∅]` and `B_E[u] = [S ⊆ 1_E] = 0` (as `|E| ≤ r < D`), so `Y_E[u] = [E ⊆ S]·[E ∩ S = ∅] = [E = ∅]`: every
  partial sum of the accumulation chain equals `1`.
- (F3) Bit `u` of every pair-XOR, mask and accumulation vector enters the output only through `T[u]`, and `T[u]`
  is the XOR of them along the chain; when the selection bits equal `u`, the output is `T[u]`. So replacing such a
  gate `g` by a function `ρ` changes the output on an execution with `c = u` exactly when `ρ ≠ g` there (the change is
  `g ⊕ ρ` in `T[u]`), provided `g` is on the chain (for a pair-XOR gate of `E ≠ ∅` and its predicate: when `π_E = 1`).

Now each gate and each replacement in `{0, 1, a, ¬a, b, ¬b}` (no NOT gates exist):
- *Mask* `Y = π_E ∧ X_E[u]` (`E ≠ ∅`): by (F1) there are executions with `(π_E, X) = (1, 1)`, `(1, 0)` and `(0, 1)`
  (an `S ⊇ E` exists as `|E| ≤ r < D`, an `S ⊉ E` as `E ≠ ∅`, `D < m`); `0`, `¬π_E`, `¬X` differ from `Y` at `(1, 1)`;
  `1`, `π_E` at `(1, 0)`; `X` at `(0, 1)`.
- *Pair XOR* `X = A ⊕ B` (with `π_E = 1`, i.e. `S ⊇ E`, or `E = ∅`): by (F1) and the all-zero database, `X` takes
  both values (refuting `0`, `1`), `B = 1` occurs (refuting `A`), `B = 0` occurs (refuting `¬A`), `A = 1` occurs
  (refuting `B`) and `A = 0` occurs (refuting `¬B`).
- *Accumulation* `P_k = P_{k−1} ⊕ Y_k`: the all-zero database gives `P_k = P_{k−1} = Y_k = 0` (refuting `1`, `¬a`,
  `¬b`); (F2) gives `P_k = P_{k−1} = 1`, `Y_k = 0` (refuting `0`, `b`); an execution with `Y_k = 1` (mask case above;
  for `k = 1`, `Y_1 = X_∅` and (F1)) refutes `a`.
- *Predicate* `π_E = π_{E'} ∧ v_p` (`|E| ≥ 2`, `E' = E \ {p}`, `p = max E`): it changes the output iff it changes
  `Y_E[u]`, i.e. iff `ρ ≠ π_E` on an execution with `X_E[u] = 1`, which by (F1) exists for every `S`. Choose `S ⊇ E`
  (refutes `0`, `¬a`, `¬b`); `S ⊇ E'`, `p ∉ S` (refutes `1`, `a`, `¬b`); `p ∈ S`, `S ⊉ E'` (refutes `b`, `¬a`) — all
  realisable since `|E| ≤ r` and `m ≥ 2D`.
- *Selection multiplexers*: their leaves are `T[u] = x_{w·s+u}` (`u < w`), `w` distinct free database bits, and the
  tree is the level-by-level tree of Part II on `w = 2^15` leaves, so the case analysis of Part II §II.5 applies
  verbatim.

`costs.py` checks the count of the built reconstruction circuit (`build_reconstruct`) against this formula for small
parameters and runs the whole protocol (`protocol_test`, §4.3 end); an exhaustive single-gate scan of the built
reconstruction circuit over every rank, mask and copy number at `(m, D, w) ∈ {(6,3,2), (6,3,4), (7,3,2), (10,5,1)}`
with the all-zero, all-one and pseudo-random databases also found no removable gate (run during preparation, not
part of the initial runs).

## 5. The cost theorem

Collecting §4, each server has `S_j = w·2^m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`, `G_A,j = m`,
`G_P,j = w·Z(m, D)`, `C_q,j = m` and `C_a,j = w·V(m, r)`. The client has `G_Q = Q(m, D)` and `G_R` as in §4.4. Both
servers are identical, so each maximum in the scored costs is that server's value:

    W = w·V(m, r) + m,   S = w·2^m,   C = m + w·V(m, r),   L = G_Q + G_R,   P = w·2^m + w·Z(m, D),

with `G_R = Σ_{s=2..r} C(m, s) + w·(3·V(m, r) − 2) + 3·(w − 1)`

with perfect correctness and perfect privacy. These are exact values, not bounds, for the circuits described.
`costs.py` evaluates exactly these expressions (`point(m, D)`).

## 6. Native points and the nominated direct sums (both theorems)

`costs.py` declares 34 instances `(m, D)`, all inside the theorem's range (odd `D`, `3 ≤ D ≤ m/2`):

    (6,3) (7,3) (8,3) (10,5) (11,5) (12,5) (14,7) (16,7) (18,9) (22,11) (42,21) (46,23) (50,25) (54,27)
    (55,27) (56,25) (56,27) (57,27) (58,27) (59,23) (59,25) (59,27) (60,23) (60,25) (61,25) (61,27) (62,23)
    (63,23) (64,23) (64,25) (65,21) (66,21) (66,23) (67,21)

The first 33 were selected for grid size `n = 10^22`: they are the Pareto-undominated copied candidates (rules
§5.2) among all odd-`D` instances within the storage cap that are admitted in the sequential order of rules §5.4
against the starter board, except four instances `(26,13)`, `(30,15)`, `(34,17)`, `(38,19)` that are left out
because their construction uses one branch outcome of `build_unrank` (the `new_msb` guard in the case
`pending_shifts[t+1] ≠ ∅`) that the exhaustive small cases do not exercise. `(67, 21)` is listed for the direct
sum below (its own copied form exceeds the storage cap at `10^22`, so the board drops it as a stand-alone
candidate).

**Nominated direct sum 1 (rules §5.3) at `n = 10^22`:** `(X, a, Y, b) = ((66, 21), 2, (67, 21), 1)`.
Coverage: `2·w·C(66, 21) + w·C(67, 21) = 5,837,116,314,016,850,903,040 + 4,250,943,402,599,228,375,040
= 10,088,059,716,616,079,278,080 ≥ 10^22`. Both parts are perfect, so the privacy errors sum to `0`. The board
computes the candidate:

    W = 26,459,828,295,303,367          S = 9,671,406,556,917,033,397,649,408
    C = 26,459,828,295,303,301          L = 79,380,292,376,007,659
    P = 212,398,372,230,084,237,812,301,824

Storage is the same as four copies of `(66, 21)` (`2·w·2^66 + w·2^67 = 4·w·2^66 ≈ 967 n`, within the cap
`1000 n`), but the 17% of padding wasted by the fourth copy is replaced by one larger instance, so `W` and `C` are
20.7% lower than for `(66, 21)` copied four times.

**Nominated direct sum 2 at `n = 10^22` (storage budget `4n`):** `(X, a, Y, b) = ((11, 5), 291,941,117,267,219,
(7, 3), 4,865,685,287,786,995)`, i.e. `a` copies of `(11, 5)` and `b = ⌈(10^22 − a·w·C(11, 5))/(w·C(7, 3))⌉` copies
of `(7, 3)`; coverage `a·w·C(11,5) + b·w·C(7,3) = 10,000,000,000,000,000,098,304 ≥ 10^22`; both parts perfect.
`a` is the largest value keeping `S ≤ 4n`. The board computes

    W = 1,916,491,352,781,958,022,518      S = 39,999,999,999,999,995,805,696  (= 4n − 4,194,304)
    C = 1,916,454,081,632,653,574,162      L = 5,918,383,403,700,226,906,356
    P = 119,591,836,734,693,841,043,456

which is 16.2% below the fewest `W` of a single copied FD instance within `S ≤ 4n` (`(7, 3)`, `W ≈ 2.286·10^21`).

**Nominated direct sums 3 and 4 (Theorem 1 with Theorem 2), storage budgets `2n` and `1.1n`.** `X = (11, 5)`
(`n_X = w·C(11, 5) = 15,138,816`) with `a` copies, and `Y` the split-download point of Theorem 2 with
`n_Y = 10^22 − a·n_X` exactly, `b = 1`; both parts perfect, so the privacy errors sum to `0`; `a` is the largest
value keeping `S` within the budget.

- Sum 3 (headline, claims 1..5): `a = 251,933,776,485,965`, `n_Y = 6,186,020,913,593,849,282,560`
  (`a·n_X + n_Y = 10^22`):

      W = 3,646,122,749,257,236,761,935      S = 19,999,999,999,999,947,735,040  (≤ 2n)
      C = 3,646,119,977,985,695,416,331      L = 20,225,660,526,693,459,003,925
      P = 62,267,473,858,007,505,469,440

  This is 27.1% below `W = n/2` of the split-download point at `n0 = 10^22` (my submission 246a6149), the only
  other kind of point within `S ≤ 2n`.
- Sum 4: `a = 100,773,510,594,386`, `n_Y = 8,474,408,365,437,539,713,024`:

      W = 4,458,449,099,702,894,704,774      S = 10,999,999,999,999,979,094,016  (≤ 1.1n)
      C = 4,458,447,991,194,278,166,539      L = 26,090,264,210,677,383,602,718
      P = 27,906,989,543,203,002,187,776

  This is 10.8% below `W = n/2`.

No other direct sums are nominated.

Other notable listed points at `10^22`: `(66, 21)` copied 4 times (`L` 25% below the starter's identical
instance), `(64, 25)` (`S ≈ 60.4 n`, `W ≈ 1.380·10^17`, the fewest `W` within `S ≤ 64 n` among FD instances) and
`(7, 3)` (`S ≈ 3.66 n`, `W ≈ 2.286·10^21`, the fewest `W` within `S ≤ 4 n`).

## 7. Relation to published work

- **Source.** The protocol is Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and
  Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008): Construction 3.1 / Fig. 3 with Theorem 3.8 for odd `D`,
  binary field, truth-table storage, with `w` copies sharing one query as in the authors' record implementation.
- **Starter.** In Part I, everything except §4.4, the protocol test and §6 is taken from the challenge's starter submission (same scheme, layout,
  circuits, counts and proofs; `costs.py` keeps its code for `V`, `Z`, `Circuit`, `build_unrank`, `build_query`,
  `Q`, the invariant checker and the small-case test unchanged).
- **What is new here.** The pair-XOR reconstruction circuit (§4.4): masking `A_E ⊕ B_E` once per set `E`
  instead of masking both blocks separately, which saves `w·(V(m, r) − 1)` gates (about 25% of `L`); a
  whole-protocol simulation test (`protocol_test`) of the built reconstruction circuit; parameter choices for
  `n = 10^22`; and the four nominated direct sums of §6. The distributive identity behind the saving is elementary; no other mathematical claim is made.
- **Known improvements, not claimed.** Shared heterogeneous Hasse tables and answering with a basis of the ball
  values.

---

# Part II — Theorem 2: split download (half of the database on each server, no query)

The second theorem of this submission. Its native points are used as the `Y` parts of two nominated direct sums
(Part I §6). Sections below are numbered II.0 to II.7; "§4.3" etc. without a prefix refer to `rules.md`.

Notation. `w = 32768` (one block). For an integer `n0 ≥ 2` put `h1 = ⌈n0/2⌉`, `h2 = ⌊n0/2⌋` (so `h1 + h2 = n0`,
`h1, h2 ≥ 1`) and `ℓ = ⌈log₂ n0⌉ = (n0 − 1).bit_length() ≥ 1`. The database is `x = (x_0, …, x_{n0−1})`.

### II.0 The theorem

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

**Listed native points.** `n0 ∈ {6,186,020,913,593,849,282,560, 8,474,408,365,437,539,713,024}` (ids
`half6186020913593849282560`, `half8474408365437539713024`), the remainders `10^22 − a·w·C(11, 5)` of the two
nominated direct sums of Part I §6. Both are even, so `h1 = h2 = n0/2`; they are used only inside those direct sums (as
stand-alone candidates they do not cover `10^22`).

### II.1 The scheme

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
`split_build_mux_tree` of `costs.py` (the same construction as the challenge's reference `M`, `reference_circuits.py`
`split_build_mux_tree`, with one-bit strings):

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

### II.2 Correctness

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

### II.3 Privacy

Server `j`'s view is `DS_j` (a fixed function of `x`), its coins (none), the query `q_j`, the blocks it reads and
the answer it sends. The query is the empty string for every index and every client coin string, the read
addresses are constants, and the answer is a fixed function of `DS_j`. Hence for every database and every two
indices `i, i'` each server's complete view has exactly the same distribution (a point mass): the statistical
distance is `0`, privacy is perfect, declared `kp = perfect`.

### II.4 Exact quantities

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
`split_build_reconstruct(n0)` and asserts the count `3·(n0 − 1)` for `n0 = 2, …, 12`; the closed form is used at the
listed point (it is a closed form, not a procedure-defined count).

### II.5 No padding (rules §5)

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
   (`split_odc_scan`, replacements `{0, 1, a, ¬a, b, ¬b}` for every gate, over every valid input: every index `< n0` and
   every database) for `n0 = 2, …, 10` and finds no removable gate. The answer, query and preprocessing circuits
   have no gates.
4. *Static duplicate reads.* The `R_j` read nodes of server `j` have distinct constant addresses.
5. *Error-only subcircuits.* None; the scheme is perfect.

### II.6 The cost script and the small-case test (rules §8.5)

`costs.py` (standard library, exact integers, deterministic) exposes `split_point(n0)`, which evaluates exactly the
theorem's expressions, `split_native_points()` (the two points of §II.0), `split_small_case_test()`, and the JSON
stdin/stdout entrypoint (`{"mode": "small_case_test"}`, which runs `split_small_case_test()` after the Theorem 1 test and reports it under `split_test`; `{"mode": "size", "k": 22}`; a separate `{"mode": "split_test"}` mode runs it alone). `split_small_case_test()`:

- builds the reconstruction circuit with `split_build_reconstruct(n0)` — the code path whose structure is counted — for
  every `n0 = 2, …, 12` (these cover both parities of `n0`, power-of-two and non-power-of-two leaf counts and the
  carried-odd-item branch), asserts its size equals `3·(n0 − 1)` and that `split_point(n0)` reports the same `G_R`;
- evaluates it, bit-sliced, on every valid input (every index `i < n0` and every database `x ∈ {0,1}^{n0}`) against
  the direct computation `x_i` (131,072 executions in total with the protocol runs below);
- runs the exhaustive single-gate ODC scan for `n0 ≤ 10` and asserts it finds nothing;
- for `n0 ≤ 9` and block widths `w ∈ {1, 2, 3, 4, 32768}`, simulates the whole protocol: builds `DS_1` and `DS_2`
  from `x`, executes the answer circuits' constant-address reads (zero-filled tail of the last block), forms the
  answers, runs the reconstruction circuit and checks the output equals `x_i` for every database and index; it
  also asserts every read address is in range.

It runs in about 3 seconds.

### II.7 Relation to published constructions; what is new (theorem 2)

This is the folklore "trivial" PIR (download the database), split between two servers that store complementary
halves; each half is a one-server trivial scheme, which is perfectly private for its server because nothing is
sent to it. The multiplexer tree is the challenge's reference `M` construction. Nothing here is mathematically
new. (The same theorem was submitted on its own in my earlier submission 246a6149 with the point `n0 = 10^22`,
which reaches the storage floor `S = P = ⌈n/2⌉`.) Here its points serve as the low-storage part of direct sums
with the finite-difference instance `(11, 5)`: per database bit, `(11, 5)` costs about `0.145` in `W` and `4.43` in
`S`, the split scheme `0.5` and `0.5`, so mixing them gives the fewest `W` within the storage budgets `S ≤ 2n` and
`S ≤ 1.1n` of rules §6.2.
