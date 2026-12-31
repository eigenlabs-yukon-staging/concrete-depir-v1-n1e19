# Split download at the storage floor, with a 2N-gate range-aware selector

> Written against `rules.md` revision 6.4, sections 2 to 8. Each server stores one half of the database and sends
> it whole; the client selects bit `i` with an explicit decoder / AND-OR / multiplexer circuit of `2N + o(N)` gates.
> Every quantity is exact for the circuits described. `costs.py` evaluates the theorem (section 0) and builds the
> selector gate by gate at small sizes (section 6). One native point is listed: `n0 = 10^19`, used by padding (§5.1
> of the rules, with `n0 = n`, so nothing is actually padded).

Notation. `w = 32768`. `⌈·⌉`, `⌊·⌋` as usual, `[P]` is 1 if `P` holds and 0 otherwise. `ℓ(N) = ⌈log₂ N⌉ =
(N−1).bit_length()` is the index width of rules §3. Bit strings are indexed from 0; "LSB first" lists the bits of an
unsigned binary number by increasing significance.

## 0. The theorem

**Theorem.** Let `N` and `l` be integers with `N ≥ 3`, `l ≥ 1` and `2^l < N`. Put `h_1 = ⌈N/2⌉`, `h_2 = ⌊N/2⌋`,
`ℓ = ℓ(N)` and `G = ⌈N / 2^l⌉`. There is a two-server PIR scheme `SPLIT(N, l)` for databases of `n0 = N` bits, with
perfect correctness (`ε_c = 0`) and perfect privacy (`ε_p = 0`), whose circuits have, for server `j ∈ {1, 2}`,

| Quantity | Server `j` |
|---|---|
| `S_j` | `h_j` |
| `R_j` | `⌈h_j / w⌉` |
| `B_j` | `⌈h_j / w⌉` |
| `U_j` | `h_j` |
| `G_A,j` | `0` |
| `G_P,j` | `0` |
| `C_q,j` | `0` |
| `C_a,j` | `h_j` |

and, for the client, `G_Q = 0` and `G_R = G_SEL(N, l)`, where

    G_SEL(N, l) = (N − f) + (N − 2^l) + dec(G, ℓ − l) + 3·(2^l − 1),      f = [G = 2]·(2^(l+1) − N),

and `dec(G, k)` is defined for integers `k ≥ 1` and `2^(k−1) < G ≤ 2^k` by

    dec(2, 1) = 0,
    for k ≥ 2, with k1 = ⌊k/2⌋, k2 = k − k1, H = ⌈G / 2^k1⌉:
    dec(G, k) = ( G − [H = 2]·(2^(k1+1) − G) − [G − (H−1)·2^k1 = 1] ) + dec(H, k2) + dec(2^k1, k1).

(The recursion is well founded: `2^(k2−1) < H ≤ 2^k2` and `2^(k1−1) < 2^k1 ≤ 2^k1`, shown in §4.3; and
`2^(ℓ−l−1) < G ≤ 2^(ℓ−l)` because `2^(ℓ−1) < N ≤ 2^ℓ`.) Hence the scored costs of the native point are

    W = w·⌈h_1/w⌉,   S = h_1,   C = h_1,   L = G_SEL(N, l),   P = h_1.

All of these are exact values (not bounds) for the circuits described below.

**Listed point.** `N = 10^19`, `l = 31` (the `l` minimising `G_SEL(10^19, l)`; `costs.best_l`). Then `ℓ = 64`,
`h_1 = h_2 = 5·10^18 = w · 152,587,890,625,000` (an exact multiple of `w`), `G = 4,656,612,874`, `ℓ − l = 33`,
`dec(G, 33) = 4,656,750,706`, `N − f = 10^19`, `N − 2^l = 9,999,999,997,852,516,352`, `3(2^l − 1) = 6,442,450,941`,
so per server

    S = U = C_a = 5,000,000,000,000,000,000,   R = B = 152,587,890,625,000,   G_A = G_P = C_q = 0,

    G_Q = 0,   G_R = 20,000,000,008,951,717,999,

and at the grid size `n = 10^19` (padding with `n0 = n`):

    W = 5,000,000,000,000,000,000      S = 5,000,000,000,000,000,000      C = 5,000,000,000,000,000,000
    L = 20,000,000,008,951,717,999     P = 5,000,000,000,000,000,000

`S = ⌈n/2⌉` is the storage floor of rules §4.3, so the candidate satisfies `⌈n/2⌉ ≤ S ≤ 1000 n`.

## 1. The scheme

**Data structures and layout.** `DS_1 = (x_0, …, x_{h_1−1})`: bit `t` of `DS_1` (position `t`) is `x_t`.
`DS_2 = (x_{h_1}, …, x_{N−1})`: bit `t` of `DS_2` is `x_{h_1 + t}`. So `S_1 = h_1`, `S_2 = h_2`, and block `b` of
`DS_j` holds positions `[b·w, (b+1)·w)`; the last block of `DS_j` is partial when `w ∤ h_j` (its positions `≥ h_j` read
as constant zeros and are not stored, rules §3). There is one copy of one structure per server, so there are no
alignment gaps.

**Preprocessing.** `Preprocess_j` outputs the listed sub-vector of its input `x`. This is wiring: no gate
(`G_P,j = 0`); writing the `S_j` bits is charged in `P` through `S_j`. Servers use no coins.

**Query.** The client uses no coins and sends the empty string to both servers: `C_q,1 = C_q,2 = 0`, `G_Q = 0`.

**Answer.** Server `j` has `R_j = ⌈h_j/w⌉` read nodes, read node `b` (`b = 0, …, R_j − 1`) at the constant address
`b` (empty offset, constant base `b`; every address lies in `[0, ⌈S_j/w⌉)`). The answer `a_j` is the first `h_j`
output wires of the concatenated reads, i.e. `a_j = DS_j` (`C_a,j = h_j` bits). The constant-zero wires past
position `h_j` of the last block are not part of the answer and feed nothing. No gate is used: `G_A,j = 0`.

**Reconstruction.** The client concatenates `a_1 ‖ a_2 = (x_0, …, x_{N−1})` (wiring) and outputs `SEL(N, l)`
applied to the `N` data wires and the `ℓ` index wires (section 4.3), which outputs `x_i` for every `i ∈ [0, N)`.

## 2. Correctness

`a_1 ‖ a_2 = x` on every execution (the reads return the stored bits, and `DS_1 ‖ DS_2 = x` by construction).
By Lemma 3 (§4.3) the selector outputs `x_i` for every `x ∈ {0,1}^N` and every index `i ∈ [0, N)`. No coin is used
anywhere, so the output equals `x_i` on every execution: `ε_c = 0` (perfect), declared `kc = "perfect"`.

## 3. Privacy

Server `j`'s view consists of `DS_j` (a fixed function of `x`), the query (the empty string for every index) and the
blocks it reads and the answer it sends (fixed functions of `DS_j`). The view is therefore identical for any two
indices: the statistical distance is exactly 0 for each server, `ε_p = 0` (perfect), declared `kp = "perfect"`.

## 4. Circuits and exact counts

Model (rules §3): a gate is any function of at most two bits, cost 1; wires, fan-out and constants are free. All
selector gates below are two-input gates with two distinct non-constant inputs; a negated literal `¬u` used as an
input is absorbed into the truth table of the consuming gate, so **no NOT gate is ever built**, and the circuit
output is a positive wire.

### 4.1 Preprocessing and storage

`S_j = h_j`, `G_P,j = 0`, `P_j = S_j + G_P,j = h_j`. Hence `S = P = h_1 = ⌈N/2⌉`.

### 4.2 Answer: `R_j = B_j = ⌈h_j/w⌉`, `U_j = h_j`, `G_A,j = 0`, `C_a,j = h_j`

The `R_j` constant addresses are pairwise distinct, so `B_j = R_j` and there is no static duplicate read. Every stored
position `t < h_j` is an answer output wire, so `U_j = h_j = S_j`. `W_j = w·R_j + G_A,j = w·⌈h_j/w⌉`, and
`W = max_j W_j = w·⌈h_1/w⌉` (because `h_1 ≥ h_2`). `C_j = C_q,j + C_a,j = h_j`, so `C = h_1`.

### 4.3 Reconstruction: the selector `SEL(N, l)` and `G_R = G_SEL(N, l)`

Inputs: data wires `x_0, …, x_{N−1}` and index wires `i_0, …, i_{ℓ−1}` (LSB first). Write `i = hi·2^l + lo` with
`lo = i mod 2^l` (wires `i_0..i_{l−1}`) and `hi = ⌊i / 2^l⌋` (wires `i_l..i_{ℓ−1}`, `k = ℓ − l` wires). For a valid
index `i < N`, `hi ∈ [0, G)`. For `h ∈ [0, G)` and `j ∈ [0, 2^l)` write `x_{h,j} = x_{h·2^l + j}` (defined iff
`h·2^l + j < N`), and let `H_j = {h ∈ [0, G) : h·2^l + j < N}`. Since `G ≥ 2` (because `2^l < N`), group `h = 0` is
full (`2^l < N`), all groups `h < G − 1` are full, and the last group `G − 1` holds `s = N − (G−1)·2^l ∈ [1, 2^l]`
data bits. So `|H_j| = G` for `j < s` and `|H_j| = G − 1` for `j ≥ s`.

**Step 1 – decoder `DEC(G, k)`.** Procedure, on `k` wires `b_0..b_{k−1}` (LSB first) carrying a value
`v ∈ [0, G)`, with `2^(k−1) < G ≤ 2^k`; it outputs literals `e_0, …, e_{G−1}`:

    DEC(G, k):
      if k = 1:                     (then G = 2)
          return e_0 = ¬b_0, e_1 = b_0                       (literals, no gate)
      k1 = ⌊k/2⌋, k2 = k − k1, H = ⌈G / 2^k1⌉
      A = DEC(H, k2) on b_{k1}..b_{k−1}                       (high part)
      B = DEC(2^k1, k1) on b_0..b_{k1−1}                      (low part, full range)
      for v = 0..G−1, with v = Hv·2^k1 + Lv:
          if H = 2 and Lv ≥ G − 2^k1:          e_v = B_{Lv}          (case F1, no gate)
          elif Hv = H − 1 and G − (H−1)·2^k1 = 1: e_v = A_{Hv}       (case F2, no gate)
          else:                                e_v = A_{Hv} ∧ B_{Lv} (one AND gate)

**Lemma 1 (range).** In `DEC(G, k)` with `k ≥ 2`: `2^(k2−1) < H ≤ 2^k2`; and for `v ∈ [0, G)` the high part
`⌊v/2^k1⌋` lies in `[0, H)` and the low part takes every value of `[0, 2^k1)`.
*Proof.* `G ≤ 2^k` gives `H ≤ 2^(k−k1) = 2^k2`. `G > 2^(k−1) = 2^(k1+k2−1)` gives `G/2^k1 > 2^(k2−1)`, and
`2^(k2−1)` is an integer, so `H = ⌈G/2^k1⌉ > 2^(k2−1)`. The high part of `v < G` is `≤ ⌊(G−1)/2^k1⌋ = H − 1`. Since
`k2 ≥ 1`, `H ≥ 2`, so `G > 2^k1` and every low value occurs with high part 0. ∎

**Lemma 2 (decoder).** For every `v ∈ [0, G)` on the wires, `e_u = [v = u]` for every `u ∈ [0, G)`.
*Proof.* Induction on `k`. For `k = 1`, `G = 2` and `e_0 = ¬b_0 = [v = 0]`, `e_1 = b_0 = [v = 1]`. For `k ≥ 2`, by
Lemma 1 and induction, `A_{H'} = [hi(v) = H']` for every `H' < H` and `B_{L'} = [lo(v) = L']` for every
`L' < 2^k1`. Fix `u = Hu·2^k1 + Lu < G`. Generic case: `e_u = A_{Hu} ∧ B_{Lu} = [hi(v) = Hu ∧ lo(v) = Lu] = [v = u]`.
Case F1 (`H = 2`, `Lu ≥ G − 2^k1`): any `v < G` with `lo(v) = Lu` has `hi(v) = 0` (since `2^k1 + Lu ≥ G`), and
`Hu = 0` too, so `B_{Lu} = [lo(v) = Lu] = [v = u]`. Case F2 (`Hu = H − 1` and the last high value admits exactly
one `v < G`, namely `(H−1)·2^k1`, so `Lu = 0`): `A_{H−1} = [hi(v) = H − 1] = [v = (H−1)·2^k1] = [v = u]`. ∎

**Count of `DEC`.** It has `dec(G, k)` gates: the `k = 1` case builds none; for `k ≥ 2` the loop builds one AND per
`v` outside F1 and F2. F1 covers the `Lv ∈ [G − 2^k1, 2^k1)` with `Hv = 0` when `H = 2`, i.e. `2^(k1+1) − G` values
(`≥ 0` because `G ≤ 2^(k1+1)` when `H = 2`); F2 covers exactly one value when `G − (H−1)·2^k1 = 1`; the two cases
are disjoint (F1 has `Hv = 0`, F2 has `Hv = H − 1 ≥ 1`). The AND gates have pairwise distinct input pairs (distinct
`(Hv, Lv)`), and `A`, `B` are disjoint sub-circuits on disjoint input wires (the same procedure applied to
different wires), so nothing merges. Adding the recursive parts gives the formula for `dec(G, k)` of section 0.
Every output of `A` and of `B` is used by the loop: `B_{L'}` by `v = L'` (high part 0, Lemma 1), and `A_{H'}` by
`v = H'·2^k1` if `H' < H − 1` or `H' = H − 1` with F2, and otherwise (`H' = H − 1`, no F2) by `v = (H−1)·2^k1`,
which is not in F1 when `H > 2`, and when `H = 2` is not in F1 because `Lv = 0 < G − 2^k1`. So no built gate is
dead.

**Step 2 – AND-OR layer.** `e = DEC(G, k)` on `hi`. For each `j ∈ [0, 2^l)`:
- if `|H_j| = 1` (which happens iff `G = 2` and `j ≥ N − 2^l`): `y_j = x_{0,j}` (no gate);
- otherwise `y_j = (x_{h_1,j} ∧ e_{h_1}) ∨ … ∨ (x_{h_c,j} ∧ e_{h_c})` over `H_j = {h_1 < … < h_c}` (`c = |H_j|`),
  as `c` AND gates and a chain of `c − 1` OR gates.

Gates: `Σ_j (|H_j| − 1) = N − 2^l` ORs (since `Σ_j |H_j| = N`), and `N − f` ANDs, where `f = #{j : |H_j| = 1} =
[G = 2]·(2^(l+1) − N)` (when `G = 2`, `s = N − 2^l` and `j ∈ [s, 2^l)`). The AND input pairs `(x_t, e_h)` are distinct
and distinct from all decoder pairs (decoder gates take only index-derived wires), and OR gates take gate outputs, so
nothing merges. **Claim:** for a valid index `i < N` with `lo(i) = j`, `y_j = x_i`. Indeed `hi(i) ∈ H_j` and by Lemma
2 exactly the term `h = hi(i)` has `e_h = 1`, so the OR equals `x_{hi(i), j} = x_i`; and if `|H_j| = 1`, then
`hi(i) = 0` and `y_j = x_{0,j} = x_i`.

**Step 3 – multiplexer tree on `lo`.** Level 0 is `(y_0, …, y_{2^l − 1})`. For `b = 0, …, l−1`, level `b+1` is
`MUX(i_b, u_{2a}, u_{2a+1})` for consecutive pairs of level `b`, where `MUX(s, a, c) = a ⊕ (s ∧ (a ⊕ c))` (3 gates;
it outputs `c` if `s = 1` and `a` otherwise). Level `l` is one wire, the output. Gates: `3·(2^l − 1)`; the inputs of
distinct MUX gates differ (they involve distinct level wires), so nothing merges. Every index value
`lo ∈ [0, 2^l)` occurs with `hi = 0` (valid since `2^l < N`), and by the standard argument the tree outputs
`y_{lo}`.

**Lemma 3 (selector).** For every `x ∈ {0,1}^N` and every `i ∈ [0, N)`, `SEL(N, l)` outputs `x_i`, and it has exactly
`G_SEL(N, l)` gates.
*Proof.* Output: Step 3 outputs `y_{lo(i)}`, which equals `x_i` by the Claim of Step 2. Count: Steps 1–3 contribute
`dec(G, ℓ − l)`, `(N − f) + (N − 2^l)` and `3(2^l − 1)` gates, with no merging between steps (the three steps' gates
have different kinds of inputs: index-only, data-and-decoder, and level wires plus `i_0..i_{l−1}`). Every gate feeds the
output: MUX gates by construction, every `y_j` is a tree leaf, every AND of Step 2 feeds its `y_j`, every `e_h`
(`h < G`) is used by Step 2 (`x_{h,0}` exists for every `h < G` and `|H_0| = G ≥ 2`), and decoder internals are live
by the "no dead gate" argument above. ∎

`costs.py` (`build_sel`) builds exactly this circuit and `sel_count`/`dec_count` evaluate the closed forms; the
small-case test (section 6) checks that the built circuit has exactly `sel_count(N, l)` gates and computes `x_i`.

## 5. No padding (rules §5, kinds 1–5)

1. **Stored bits.** Every stored position `t < h_j` of `DS_j` is an answer output wire on every execution, so
   `U_j = S_j`; there are no headers, copies or alignment gaps.
2. **Message bits.** Queries are empty. Answer bit `t` of `a_1` is `x_t`, and answer bit `t` of `a_2` is
   `x_{h_1+t}`; each is the client's output when `i` is that position (for the database with only that bit set,
   changing it flips the output), so no answer bit is ignored on every execution. Two different answer bits are
   different database bits, so no answer bit equals another on every execution.
3. **Removable gates and reads.** The servers have no gates. Each read node feeds answer outputs whose bits are used
   (item 2), so no read is removable. Selector: (i) no dead gate and no NOT gate (§4.3); (ii) no gate is constant or
   equal to one of its inputs (or its negation) on all valid executions: a decoder AND `A_H ∧ B_L` built outside F1/F2
   differs from `B_L` because `L` occurs with at least two high values, and from `A_H` because high value `H` occurs
   with at least two low values (F1/F2 are exactly the cases where one of these fails, and there no gate is built);
   an AND `x_t ∧ e_h` of Step 2 is observed exactly when `lo = j`, where `e_h` is not constant (since `|H_j| ≥ 2`) and
   `x_t` is a free data bit; an OR of the chain is observed when `lo = j` and either side can be the only true term;
   MUX gates select between two different free leaves on executions where the select bit varies. (iii) The
   exact single-gate output-level scan with replacements `{0, 1, a, ¬a, b, ¬b}` over **all** valid executions (every
   `i < N` and every database `x ∈ {0,1}^N`) is run inside `small_case_test()` for all 22 admissible `(N, l)` with
   `3 ≤ N ≤ 12`, and finds no removable gate. The challenge's own `checkers/odc_scan.py` (`scan_circuit_odc`, with
   the index and data wires as the scanned inputs) also reports zero removable gates on all 25 admissible `(N, l)` with
   `N ≤ 13` exhaustively, and on 293 further instances (`14 ≤ N ≤ 69` and `N ∈ {129, 200, 257, 300}`, every admissible
   `l`) over every index and `2N + 26` databases (zero, all-ones, every unit vector, 24 random) – a sampled
   scan can only produce false positives, never false negatives, and it produced none.
4. **Static duplicate reads.** The `R_j` read addresses are distinct constants.
5. **Error-only subcircuits.** None; both errors are exactly zero.

## 6. Cost script and small-case test (rules §8.5)

`costs.py` (standard library, exact integers) contains:

- `dec_count(G, k)` and `sel_count(N, l)`: the closed forms of section 0; `best_l(N)`: the smallest `l` minimising
  `sel_count(N, l)` over `1 ≤ l ≤ ℓ − 1` with `2^l < N`;
- `point(N)`: the per-server quantities of section 0 for `SPLIT(N, best_l(N))`; `native_points()` returns the one
  listed point `N = 10^19` (`l = 31`);
- `build_dec`, `build_sel`: the gate-level construction of §4.3 (the same code for every `(N, l)`; the gate
  builder absorbs input negations into truth tables, merges identical gates, and asserts that no gate is degenerate);
- `small_case_test()`: for **every** `N ∈ [3, 80]` and **every** admissible `l` (354 instances), it builds `SEL(N, l)`,
  asserts that its gate count equals `sel_count(N, l)` and that every node feeds the output, and evaluates it on
  **every** index `i < N` against `x_i`: on **all** `2^N` databases for `N ≤ 12`, and otherwise on `2N + 66`
  databases (zero, all-ones, each unit vector and its complement, 64 seeded random ones; the exhaustive range
  `N ≤ 12` already contains every branch of the construction, see below). It also runs the single-gate ODC scan of
  §5 item 3 for all `N ≤ 12`, and checks the gate count against `sel_count` on 20 further built instances with
  `N ∈ {1000, 4097, 5000, 65537, 100000}` (374 instances in total). Runtime about 3 s.

Branch coverage: the listed point's construction (`N = 10^19`, `l = 31`, `G = 4,656,612,874`, `k = 33`) uses the
decoder branches `k = 1` (33 times), generic AND, `H = 2` with case F1 (once), and case F2 (twice); the Step-2 branch
`|H_j| = 1` is not used there (`G > 2`). The small cases exercise every one of these branches many times (e.g. F1
178 times and F2 304 times over `N ∈ [3, 80]`), and also the `|H_j| = 1` branch (`G = 2`, e.g. `N = 5, l = 2`).

The stdin entry point: `{"mode": "small_case_test"}` runs the test; `{"mode": "size", "k": 19}` prints the native
point in the checker's format, the pad conversion and the scores.

## 7. Relation to published work

Downloading the whole database is the folklore trivial PIR scheme (Chor, Goldreich, Kushilevitz, Sudan 1995 discuss
it as the baseline; rules §4.2 mentions it). Splitting it across two servers, each holding half, is the
folklore observation that with two non-colluding servers that store different structures, each server can hold one
half and the scheme stays perfectly private (no query at all). It meets the storage floor `S_1 + S_2 = n` of rules
§4.3, and with `S_j = n/2` the single-server lower bound for perfect privacy forces each server to communicate and
read essentially all of its half, so `W`, `S`, `C` and `P` are all at the floor `n/2`. The selector is the classical
`2N + o(N)` multiplexer construction (decode the high address bits, AND-OR per low address value, then a small
multiplexer tree; cf. the `2N` upper/lower bounds for the storage-access function, Klein–Paterson 1980, Paul 1977),
made exact and range-aware for `N` that is not a power of two (cases F1/F2 and `|H_j| = 1`) so that no gate is
redundant on valid indices. What is new here: the exact circuit, its exact count `G_SEL`, and the point. No other
mathematical claim is made.
