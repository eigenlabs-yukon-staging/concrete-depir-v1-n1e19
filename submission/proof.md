# FDZ: finite differences with split data in the zero blocks, W 15.5% below n/2 within S ≤ n at n = 10^19

> Written against `rules.md` revision 6.4, sections 2 to 8. This submission states three theorems and one direct sum:
> - **Part I** is the split-download scheme `SPLIT(N, l)`, restated in full from my earlier submission `72e17761`.
> - **Part II** is the challenge starter's finite-difference theorem, restated verbatim. Its code is unchanged in
>   `costs.py`.
> - **Part III** is new: **FDZ(m, D)**. In the starter's scheme every block at a point of weight `< D` is
>   identically zero. FDZ stores split-download records in those blocks instead. Each server additionally sends
>   them (constant-address reads), and the client drops the zero-block reads from the finite-difference
>   reconstruction. The finite-difference part keeps all its costs, and the database grows from `w·C(m, D)` to
>   `w·(C(m, D) + 2·V(m, D−1))` bits at the same storage `w·2^m` per server. For `D = m/2` that is exactly `w·2^m`.
> - **Part IV** nominates the direct sum of `FDZ(18, 9)` copies with one split point (rules §5.3).
>
> Within each part, "§k" refers to that part's own section `k`; "rules §k" refers to `rules.md`. `costs.py`
> evaluates all three theorems and the nomination.

## Headline candidate

`(X, a, Y, b) = (FDZ(18, 9), 1,164,153,218, SPLIT(2,313,682,944), 1)`. Its exact costs at `n = 10^19` are:

    W = 4,227,066,061,172,652,836     S = 9,999,999,998,843,158,528     C = 4,227,066,040,217,894,930
    L = 16,909,012,688,107,828,735     P = 46,653,823,842,901,688,320

`S ≤ n`, and `W` is 15.46% below `5·10^18`, the `W` of split download.

**Why it helps.** Each server stores `w·2^18` bits per `FDZ(18, 9)` copy, which covers `w·2^18` data bits. That
is 1 stored bit per data bit, twice split download's 1/2, but still inside the budget `S ≤ n`. Its work is
`w·(V(18, 4) + V(18, 8)) = w·110,810` per `w·262,144` data bits, about `0.4227` per bit against split download's
`0.5`:
- the finite-difference records (`C(18, 9) = 48,620` of every `262,144`) cost only `V(18, 4)/C(18, 9) ≈ 0.083`
  reads per bit;
- the split records in the zero blocks cost `0.5` per bit, as in split download.

Almost all of the database goes into `FDZ(18, 9)` copies; the split point `Y` covers the remainder that is smaller
than one copy.

The instance and the copy count were chosen by a parameter search over odd `D ≤ m/2`, `m ≤ 25`, under `S ≤ n`.
The search is descriptive; no optimality is claimed.

## Part I. Split download (from submission 72e17761)

Notation. `w = 32768`. `⌈·⌉`, `⌊·⌋` as usual, `[P]` is 1 if `P` holds and 0 otherwise. `ℓ(N) = ⌈log₂ N⌉ =
(N−1).bit_length()` is the index width of rules §3. Bit strings are indexed from 0; "LSB first" lists the bits of an
unsigned binary number by increasing significance.

### I.0 The theorem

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

**Listed point (Part I).** One split-download point is listed, the `Y` part of the nominated direct sum
(Part IV). `l = best_l(N)` is the smallest `l` minimising `G_SEL(N, l)`. `N` is even and `h_1 = h_2 = N/2` is an
exact multiple of `w`, so `R_j = B_j = N/(2w)` and the last block is full:

| `N` | `l` | `ℓ(N)` | `G` | `dec(G, ℓ − l)` | `S_j = U_j = C_a,j = N/2` | `R_j = B_j` | `G_R = G_SEL(N, l)` |
|---|---|---|---|---|---|---|---|
| `2,313,682,944` | 15 | 32 | `70,608` | `71,239` | `1,156,841,472` | `35,304` | `4,627,502,660` |

For this point, `G_A,j = G_P,j = C_q,j = G_Q = 0`, and both error bounds are perfect.

### I.1 The scheme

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

### I.2 Correctness

`a_1 ‖ a_2 = x` on every execution (the reads return the stored bits, and `DS_1 ‖ DS_2 = x` by construction).
By Lemma 3 (§4.3) the selector outputs `x_i` for every `x ∈ {0,1}^N` and every index `i ∈ [0, N)`. No coin is used
anywhere, so the output equals `x_i` on every execution: `ε_c = 0` (perfect), declared `kc = "perfect"`.

### I.3 Privacy

Server `j`'s view consists of `DS_j` (a fixed function of `x`), the query (the empty string for every index) and the
blocks it reads and the answer it sends (fixed functions of `DS_j`). The view is therefore identical for any two
indices: the statistical distance is exactly 0 for each server, `ε_p = 0` (perfect), declared `kp = "perfect"`.

### I.4 Circuits and exact counts

Model (rules §3): a gate is any function of at most two bits, cost 1; wires, fan-out and constants are free. All
selector gates below are two-input gates with two distinct non-constant inputs; a negated literal `¬u` used as an
input is absorbed into the truth table of the consuming gate, so **no NOT gate is ever built**, and the circuit
output is a positive wire.

#### I.4.1 Preprocessing and storage

`S_j = h_j`, `G_P,j = 0`, `P_j = S_j + G_P,j = h_j`. Hence `S = P = h_1 = ⌈N/2⌉`.

#### I.4.2 Answer: `R_j = B_j = ⌈h_j/w⌉`, `U_j = h_j`, `G_A,j = 0`, `C_a,j = h_j`

The `R_j` constant addresses are pairwise distinct, so `B_j = R_j` and there is no static duplicate read. Every stored
position `t < h_j` is an answer output wire, so `U_j = h_j = S_j`. `W_j = w·R_j + G_A,j = w·⌈h_j/w⌉`, and
`W = max_j W_j = w·⌈h_1/w⌉` (because `h_1 ≥ h_2`). `C_j = C_q,j + C_a,j = h_j`, so `C = h_1`.

#### I.4.3 Reconstruction: the selector `SEL(N, l)` and `G_R = G_SEL(N, l)`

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

### I.5 No padding (rules §5, kinds 1–5)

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

### I.6 Cost script and small-case test (rules §8.5)

`costs.py` (standard library, exact integers) contains:

- `dec_count(G, k)` and `sel_count(N, l)`: the closed forms of section 0; `best_l(N)`: the smallest `l` minimising
  `sel_count(N, l)` over `1 ≤ l ≤ ℓ − 1` with `2^l < N`;
- `split_point(N)`: the per-server quantities of section I.0 for `SPLIT(N, best_l(N))`;
- `build_dec`, `build_sel`: the gate-level construction of §4.3 (the same code for every `(N, l)`; the gate
  builder absorbs input negations into truth tables, merges identical gates, and asserts that no gate is degenerate);
- `split_small_case_test()`: for **every** `N ∈ [3, 80]` and **every** admissible `l` (354 instances), it builds `SEL(N, l)`,
  asserts that its gate count equals `sel_count(N, l)` and that every node feeds the output, and evaluates it on
  **every** index `i < N` against `x_i`: on **all** `2^N` databases for `N ≤ 12`, and otherwise on `2N + 66`
  databases (zero, all-ones, each unit vector and its complement, 64 seeded random ones; the exhaustive range
  `N ≤ 12` already contains every branch of the construction, see below). It also runs the single-gate ODC scan of
  §5 item 3 for all `N ≤ 12`, and checks the gate count against `sel_count` on 20 further built instances with
  `N ∈ {1000, 4097, 5000, 65537, 100000}` (374 instances in total). Runtime about 3 s.

Branch coverage: the listed construction's decoder uses the base case `k = 1` 17 times, the fold F1 1 time(s), the fold F2 2 time(s),
and generic ANDs. The Step-2 branch `|H_j| = 1` is not used (`G > 2`). The exhaustive small cases exercise all of
these many times.

### I.7 Relation to published work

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


## Part II. Finite differences (the challenge starter's theorem, restated verbatim)

Notation. `w = 32768` (one block). `C(a, b)` is a binomial coefficient, zero when `b < 0` or `b > a`.
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m−1}`. For `U ⊆ [m]`, `1_U ∈ {0,1}^m` is its indicator vector and
`int(x) = Σ_p x_p 2^p`. All arithmetic on bits is over F₂; ⊕ is XOR.

### II.0 The theorem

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
    G_R = Σ_{s=2..r} C(m, s) + w·(4·V(m, r) − 3) + 3·(w − 1),

where

    Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m−p−1, t−1) · (2^p − V(p, D−t)),

and `Q(m, D)` is the number of gates of the query circuit of §4.3, an integer computed exactly by `costs.py`.
Hence the scored costs are

    W = w·V(m, r) + m,      S = w·2^m,      C = m + w·V(m, r),
    L = Q(m, D) + Σ_{s=2..r} C(m, s) + w·(4·V(m, r) − 3) + 3·(w − 1),
    P = w·2^m + w·Z(m, D),

with error bounds ε_c = ε_p = 0 (perfect).

### II.1 The scheme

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

**Reconstruction.** For every listed `E`, the client forms the predicate `π_E = [E ⊆ S]`. It XORs, bitwise over the
`w` positions, all blocks (from both servers) whose `E` has `π_E = 1`, and outputs bit `c` of the result.

### II.2 Correctness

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

### II.3 Privacy

Server `j`'s view is its structure `DS_j`, which is a fixed function of the database, and the query `q_j`. The
blocks it reads and the answer it sends are deterministic functions of these two, and servers use no coins.
`q_1 = z` is uniform on `{0,1}^m`, and for every fixed `v`, `q_2 = z ⊕ v` is uniform too. So for every database
and every two indices, each server's complete view has exactly the same distribution: privacy is perfect.

### II.4 Circuits and exact gate counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3).
Every circuit below folds constants, removes unreachable gates, and uses one uniform structural construction across all `(m, D)` (no size-capped pruning). Section 4.3 states plainly which `(m, D)` have been exhaustively verified to contain zero single-gate restricted-ODC removable gates (`{0, 1, a, ¬a, b, ¬b}` and absorbable `NOT`s) and which larger instances are covered by construction plus witness-targeted sampling.

#### II.4.1 Preprocessing: `G_P,j = w·Z(m, D)`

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

#### II.4.2 Answer: `G_A,j = m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`

The read for `E` uses the address `int(q_j ⊕ 1_E)`, whose bits are `q_{j,p}` for `p ∉ E` and `¬q_{j,p}` for
`p ∈ E`, with constant base 0. The circuit computes `¬q_{j,p}` once for each `p` and reuses it, so it uses `m` NOT
gates; every coordinate lies in some `E` because `r ≥ 1`. There are `V(m, r)` read nodes. Their addresses are
distinct for every `q_j`, giving `B_j = V(m, r)`. Every bit of every block read is an answer output, giving
`U_j = w·V(m, r)`. The answer is the concatenation of the read outputs, which is wiring.

#### II.4.3 Query: `G_Q = Q(m, D)`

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

**Restricted-ODC verification scope (exhaustive vs. sampled):**
- *Exhaustively verified `0` removable gates (`{0, 1, a, ¬a, b, ¬b}` and absorbable `NOT`s):* all **83** odd-`D`
  parameter pairs with `3 ≤ D ≤ m/2` and `C(m, D) ≤ 50,000` (`D = 3, m = 6..67`; `D = 5, m = 10..24`;
  `D = 7, m = 14..18`; `D = 9, m = 18` — covering all 10 exhaustive small cases and both `10^9` instances `(16, 5)`
  and `(23, 5)`).
- *Exact full-circuit witness certification (`0` removable gates across 100% of gates via explicit valid ranks in
  `[0, C(m, D))`):* the 6 larger listed instances `(20, 7)` (`7.75 × 10^4` ranks), `(29, 5)` (`1.19 × 10^5`),
  `(23, 9)` (`8.17 × 10^5`), `(29, 7)` (`1.56 × 10^6`), `(27, 11)` (`1.30 × 10^7`), and `(32, 13)` (`3.47 × 10^8`).
- *Covered by uniform structural construction (plus dense witness-targeted sampling on launch headlines):* every
  remaining `(m, D)` with `C(m, D) > 50,000` not in the 6 witness-certified instances above (including `(33, 9)` at
  `3.86 × 10^7` ranks, `(36, 9)` at `9.41 × 10^7` ranks, and all instances with `C(m, D) > 3.5 × 10^8`). On the
  `10^{16}` and `10^{24}` launch instances — `(40, 17)` (`1,500` sampled gates), `(46, 13)` (`1,500` sampled gates),
  `(65, 29)` (`800` sampled gates), and `(74, 25)` (`800` sampled gates) — dense state-stratified and
  `(p, t, j)`-targeted sampling found `0` candidate removable gates and `0` absorbable NOTs. No all-`(m, D)` analytic
  proof is claimed that rules out an isolated multi-step arithmetic coincidence at arbitrary unverified sizes.

**Exact `Q(m, D)` values for the 31 listed points:**

| `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` |
|---|---:|---|---:|---|---:|---|---:|
| (16, 5) | 766 | (20, 7) | 1,597 | (23, 5) | 1,486 | (23, 9) | 2,670 |
| (27, 11) | 4,380 | (29, 5) | 2,220 | (29, 7) | 3,449 | (32, 13) | 7,561 |
| (33, 9) | 6,051 | (35, 15) | 10,004 | (36, 9) | 7,200 | (36, 15) | 10,865 |
| (40, 17) | 15,184 | (41, 11) | 11,520 | (41, 17) | 16,197 | (43, 13) | 15,057 |
| (45, 19) | 21,703 | (46, 13) | 17,295 | (51, 15) | 24,725 | (52, 23) | 33,922 |
| (53, 17) | 30,430 | (53, 23) | 35,806 | (56, 17) | 34,445 | (56, 25) | 42,492 |
| (60, 19) | 44,373 | (61, 27) | 55,311 | (64, 21) | 55,917 | (65, 29) | 67,348 |
| (66, 21) | 59,931 | (70, 23) | 73,455 | (74, 25) | 89,085 |  |  |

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
  - *Source lines (`trace.Trace` over `build_unrank` + helpers):* **289** lines executed by the 10 exhaustive
    `SMALL_CASES` alone vs. **274** lines executed by all 31 listed `PARAMS` (**0** missing lines).
  - *Bytecode instructions (`sys.settrace` `f_lasti` across all `costs.py` functions):* during `build_unrank`,
    **2,781** distinct instructions executed by `SMALL_CASES` vs. **2,647** executed by all 31 listed `PARAMS`
    (**0** missing instructions); during full `build_query`, **2,945** distinct instructions executed by
    `SMALL_CASES` vs. **2,811** executed by all 31 listed `PARAMS` (**0** missing instructions).
- *Executable subset assertion:* `costs.branch_coverage_report(SMALL_CASES, PARAMS)` — invoked and asserted inside
  `costs.small_case_test()` — verifies mechanically that the set of rule-level tags fired by all 31 listed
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

| Construction branch | Exhaustive firings (`SMALL_CASES`) | Listed `PARAMS` firings (31 pts) | Exhaustive `(m, D)` cases firing it |
|---|---:|---:|---|
| `block_hull_collapse` | 8 | 12,651 | `(15,3)`×8 |
| `carry_kb0` | 523 | 166,971 | `(6,3)`×8, `(7,3)`×16, `(8,3)`×22, … (all 10) |
| `carry_kb1` | 536 | 155,482 | `(6,3)`×15, `(7,3)`×22, `(8,3)`×29, … (all 10) |
| `const_zero` | 38 | 485 | `(6,3)`×3, `(7,3)`×3, `(8,3)`×3, … (all 10) |
| `iv_hull_collapse` | 1 | 188 | `(15,3)`×1 |
| `rule1_skip_t1` | 63 | 891 | `(6,3)`×3, `(7,3)`×4, `(8,3)`×5, … (all 10) |
| `rule2_trim_rem_w` | 176 | 14,526 | `(6,3)`×6, `(7,3)`×8, `(8,3)`×10, … (all 10) |
| `rule3_cap_prefix_skip` | 18 | 2,637 | `(8,3)`×1, `(9,3)`×1, `(10,3)`×1, … (8 cases) |
| `rule3_only_msb_ge` | 1 | 0 | `(6,3)`×1 |
| `rule4_normal_kb0` | 346 | 153,813 | `(6,3)`×5, `(7,3)`×8, `(8,3)`×11, … (all 10) |
| `rule4_normal_kb1` | 335 | 143,015 | `(6,3)`×7, `(7,3)`×11, `(8,3)`×16, … (all 10) |
| `rule4b_1step_kb0` | 13 | 969 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1, … (all 10) |
| `rule4b_1step_kb1` | 15 | 1,071 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1, … (all 10) |
| `rule4b_multistep_kb1` | 2 | 520 | `(14,7)`×2 |
| `rule4b_pend_skip` | 4 | 3,339 | `(14,7)`×4 |
| `rule5_guarded` | 222 | 15,385 | `(6,3)`×7, `(7,3)`×10, `(8,3)`×13, … (all 10) |
| `rule5_t1_dom` | 12 | 0 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2, … (6 cases) |
| `rule5_unguarded` | 17 | 32 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2, … (all 10) |
| `rule5b_final_p1` | 2 | 0 | `(6,3)`×1, `(7,3)`×1 |
| `rule5b_skip_or_above` | 1 | 0 | `(7,3)`×1 |
| `rule5b_stay1` | 2 | 0 | `(6,3)`×1, `(7,3)`×1 |

In addition, `small_case_test()` runs supplementary functional checks on `REGIME_CASES` (9 larger instances
including all six `10^9`/`10^{16}`/`10^{24}` launch points; 205 to 239 deduplicated deterministic `(s, z)` inputs
per case, +143,832 output-wire checks → 2,058,814,168 total in ~8–11 s); **no** §8.5 branch coverage is claimed
from `REGIME_CASES`.

#### II.4.4 Reconstruction: `G_R`

- **Predicates.** `π_∅ = 1`, and `π_{{p}} = v_p` is a wire. For `|E| ≥ 2`, `π_E = π_{E \ {max E}} ∧ v_{max E}`
  is one AND: `Σ_{s=2..r} C(m, s)` gates.
- **Accumulation.** There are `N = 2·V(m, r)` blocks, `V(m, r)` from each server. For every block except the two
  with `E = ∅`, AND each of its `w` bits with `π_E`: `w·(N − 2)` gates. XOR the `N` masked blocks bitwise:
  `w·(N − 1)` gates. Together that is `w·(2N − 3) = w·(4·V(m, r) − 3)`.
- **Selection.** Output bit `c` with a tree of `w − 1` two-way multiplexers `a ⊕ (sel ∧ (a ⊕ b))`, 3 gates each,
  on the 15 wires of `c`: `3·(w − 1)`.

No gate here has a constant input, and all input pairs differ, so the total is exact.

### II.5 The cost theorem

Collecting §4, each server has `S_j = w·2^m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`, `G_A,j = m`,
`G_P,j = w·Z(m, D)`, `C_q,j = m` and `C_a,j = w·V(m, r)`. The client has `G_Q = Q(m, D)` and `G_R` as in §4.4. Both
servers are identical, so each maximum in the scored costs is that server's value:

    W = w·V(m, r) + m,   S = w·2^m,   C = m + w·V(m, r),   L = G_Q + G_R,   P = w·2^m + w·Z(m, D),

with perfect correctness and perfect privacy. These are exact values, not bounds, for the circuits described.
`costs.py` evaluates exactly these expressions (`point(m, D)`).

### II.6 Native points

`costs.py` declares 31 instances `(m, D)`. For each grid size `10^9, …, 10^24`, they include the instance whose
padded or copied form (applied by the board, rules §5) has the fewest `W` within `S ≤ 16n`, and the one with the
fewest `W` within the storage cap:

    (16,5) (20,7) (23,5) (23,9) (27,11) (29,5) (29,7) (32,13) (33,9) (35,15) (36,9) (36,15) (40,17)
    (41,11) (41,17) (43,13) (45,19) (46,13) (51,15) (52,23) (53,17) (53,23) (56,17) (56,25) (60,19)
    (61,27) (64,21) (65,29) (66,21) (70,23) (74,25)

For example, `(18, 7)` is not listed, but `(16, 5)` at `n0 = w·4368 ≈ 1.43·10^8` copied seven times gives the
fewest `W` within `16n` at `10^9`. `(74, 25)` at `n0 ≈ 1.15·10^24` gives the fewest `W` within the cap at `10^24`:
`W = 883,749,491,515,588,682`. No direct sums are nominated.

### II.7 Relation to published work

- **Source.** The protocol is Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and
  Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008): Construction 3.1 / Fig. 3 with Theorem 3.8 for odd `D`,
  binary field, truth-table storage, with `w` copies sharing one query as in the authors' record implementation.
- **What is new here.** The block layout (one 4 KiB record per evaluation point), the explicit circuits and their
  exact gate counts, and the parameter choices. No new mathematical claim is made.
- **Known improvements, deliberately not claimed.** A cheaper client (about 25% fewer reconstruction gates in the
  project's cube lane), shared heterogeneous Hasse tables (the wy lane, 21–24% fewer `W` within `16n` from `10^12`),
  and answering with a basis of the ball values. These are left to solvers.


## Part III. FDZ(m, D): finite differences whose zero blocks hold split-download records

Notation as in Part II: `w = 32768`; `V(m, t) = Σ_{s ≤ t} C(m, s)`; `f_c` is the homogeneous degree-`D`
multilinear polynomial of copy `c` (Part II §1). For `y ∈ {0,1}^m`, `|y|` is its weight. A point `y` is **heavy**
if `|y| ≥ D` and **light** otherwise. `ℓ(N) = (N−1).bit_length()`.

### III.0 The theorem

**Theorem.** Let `m` and `D` be integers with `D` odd and `3 ≤ D ≤ m/2`, and put:
- `r = (D−1)/2`, `C = C(m, D)`, `Z0 = V(m, D−1)` (the number of light points);
- `G = C + 2·Z0`, `n0 = w·G`;
- `ℓ_s = ℓ(G)` and `rw = ℓ(C)`, the starter's rank width.

There is a two-server PIR scheme `FDZ(m, D)` for databases of `n0` bits, with perfect correctness and perfect
privacy, whose circuits have, for each server `j ∈ {1, 2}`:

| Quantity | Value |
|---|---|
| `S_j` | `w·2^m` |
| `R_j` | `V(m, r) + Z0` |
| `B_j` | `V(m, r) + Z0` |
| `U_j` | `w·(V(m, r) + Z0)` |
| `G_A,j` | `m` |
| `G_P,j` | `w·Z(m, D)` (the starter's `Z`, Part II §0) |
| `C_q,j` | `m` |
| `C_a,j` | `w·(V(m, r) + Z0)` |

and, for the client,

    G_Q = Q(m, D)                                    (the starter's query circuit, Part II §4.3),
    G_R = G_pred(m, D) + 2·w·N_b + 3·(w − 1),        N_b = 2·V(m, r) + 2·Z0,

where `G_pred(m, D)` is the number of gates of the predicate circuit of §4.4, a procedure-defined count (rules §3)
computed exactly by `costs.gpred_count`.

**Listed point `(m, D) = (18, 9)`.** Here:
- `r = 4`, `C = 48,620`, `Z0 = 106,762`, `G = 262,144 = 2^18` (because `D = m/2`), `ℓ_s = 18` and `rw = 16`;
- `V(18, 4) = 4,048`, `N_b = 221,620`;
- `n0 = S_j = 8,589,934,592`.

Per server:

    R = B = 110,810,   U = C_a = 3,631,022,080,   G_A = C_q = 18,   G_P = w·960,858 = 31,485,394,944

    G_Q = Q(18, 9) = 1,395,   G_pred(18, 9) = 544,676,   G_R = 544,676 + 14,524,088,320 + 98,301 = 14,524,731,297

so the native point has `W = w·R + 18 = 3,631,022,098`.

### III.1 The scheme

**Index.** The index `i ∈ [0, n0)` arrives on `15 + ℓ_s` wires. The low 15 wires are the copy number
`c = i mod w`, and the other `ℓ_s` wires are the record number `s = ⌊i/w⌋ ∈ [0, G)`. Records `s < C` are
**finite-difference records**: `x_{w·s + c}` is the coefficient `a^c_T` of the `D`-set `T` of colex rank `s`, as in
the starter. Records `s = C + k`, `0 ≤ k < 2·Z0`, are **split records**.

**Data structure.** Number the light points `λ_0 < λ_1 < … < λ_{Z0−1}` as integers. Server `j ∈ {1, 2}` stores
`2^m` blocks; block number `int(y)` holds:
- for heavy `y`: the `w` bits `f_0(y), …, f_{w−1}(y)`, exactly as in the starter;
- for light `y = λ_k`: split record `(j−1)·Z0 + k`, so bit `c` of the block is `x_{w·(C + (j−1)·Z0 + k) + c}`.

So `S_j = w·2^m`, every block is one record, and there are no gaps. The two servers' structures differ only in the
light blocks. In the starter's scheme the light blocks are identically zero: `f_c(y) = 0` whenever `|y| < D`,
because every monomial has degree `D`.

**Preprocessing.** The heavy blocks are computed by the starter's zeta-transform circuit (Part II §4.1). In that
circuit every light point stays the constant 0, so it charges no gate for them. The light blocks are copies of
database bits (wiring).

**Query.** This is exactly the starter's. The client feeds the low `rw` wires of `s` (as the rank) to the
starter's query circuit, which outputs `v` (`m` wires) and `q_2 = z ⊕ v`. It sends `q_1 = z` and `q_2`. For
`s < C` the low `rw` bits are `s` itself, and `v = 1_S` for the `D`-set `S` of rank `s`. For `s ≥ C`, `v` is
whatever the circuit outputs on those bits. The client keeps the index, `z`, `v` and `q_2` as state (wires).

**Answer.** Server `j` receives `q_j`:
1. For each `E ⊆ [m]` with `|E| ≤ r`, in the starter's order, it reads block `int(q_j ⊕ 1_E)` (exactly the
   starter's `V(m, r)` read nodes and `m` NOT gates).
2. It then reads the `Z0` light blocks at the constant addresses `λ_0, …, λ_{Z0−1}`.

It sends all `V(m, r) + Z0` blocks in this order.

**Reconstruction.** The client computes:
- the one-hot `e_v = [s = v]` for `v ∈ [C, G)` (the split-record predicates) and `F = [s < C]`;
- for every server `j` and listed `E`, the predicate `ρ_{j,E} = [E ⊆ v] ∧ [|q_j ⊕ 1_E| ≥ D]`, where `[E ⊆ v]` is
  the starter's `π_E` (for `s < C`, `[E ⊆ S]`);
- per bit position `t < w`:
  - `FD_t = ⊕_{j,E} ρ_{j,E} ∧ (bit t of server j's block E)`;
  - `SP_t = ⊕_{k < 2 Z0} e_{C+k} ∧ (bit t of split block k)`, where split block `k` is server 1's light block `k`
    for `k < Z0` and server 2's light block `k − Z0` otherwise;
  - `out_t = SP_t ⊕ (F ∧ FD_t)`.

It outputs `out_c`, selected by the starter's multiplexer tree on the 15 wires of `c`.

### III.2 Correctness

Fix the database, the index and `z`.

*Case `s < C`.* `F = 1`, and every `e_{C+k}` is 0, so `SP_t = 0` and `out_t = FD_t`. Since `v = 1_S`,
`ρ_{j,E} = π_E ∧ [|q_j ⊕ 1_E| ≥ D]`. If the point `y = q_j ⊕ 1_E` is heavy, server `j`'s block `E` is `f(y)`,
exactly as in the starter. If `y` is light, the block holds split data, but the predicate drops it. In the
starter's scheme that block would be `f(y) = 0`, so dropping it changes nothing. Hence `FD_t` equals the starter's
reconstruction XOR (Part II §2, Lemmas 1–2), and `out_c = a^c_S = x_i`.

*Case `s = C + k ≥ C`.* `F = 0`, so `out_t = SP_t`. Exactly one predicate `e_{C+k}` is 1. Split block `k` is
server 1's light block `k` (`k < Z0`) or server 2's light block `k − Z0`. By the data structure, either way it holds
split record `k`, that is, the bits `x_{w·(C+k) + t}`. So `out_c = x_{w·s + c} = x_i`.

The output is right for every database, index and coin string: `ε_c = 0`. (The value of `v` for `s ≥ C` does not
matter for correctness.)

### III.3 Privacy

Server `j`'s view is its structure `DS_j` (a fixed function of the database), its query `q_j`, the blocks it reads
(at addresses that are fixed functions of `q_j`) and its answer. `q_1 = z` is uniform on `{0,1}^m`. For every fixed
`v`, `q_2 = z ⊕ v` is uniform, and this holds for every index, including `s ≥ C`, whatever `v` is then. So each
server's view has the same distribution for every index: `ε_p = 0`.

### III.4 Circuits and exact counts

#### III.4.1 Preprocessing: `G_P,j = w·Z(m, D)`, `S_j = w·2^m`

The heavy values come from the starter's zeta transform (Part II §4.1). Its non-constant intermediate values satisfy
`t ≤ D` and `a ≥ D − t` with `t + a = |y|`, so light points are constant 0 throughout and charge no gate. Storing a
light block is wiring. `costs.fdz_count_check` builds this circuit at small `(m, D)` and record widths, and asserts
both facts: light points constant zero, and gate count `w·Z(m, D)`.

#### III.4.2 Answer: `G_A,j = m`, `R_j = B_j = V(m, r) + Z0`, `U_j = w·(V(m, r) + Z0)`

The finite-difference reads, their addresses and their `m` NOT gates are the starter's (Part II §4.2). These NOT
gates feed only read addresses (rules §5 exemption). The `Z0` light reads have constant addresses (empty offset,
constant base `λ_k`) and need no gates.

So `R_j = V(m, r) + Z0`. For the worst case, take `|q_j| ≥ D + r` (possible since `m ≥ 2D ≥ D + r`). Then every
point `q_j ⊕ 1_E` is heavy: the finite-difference reads address `V(m, r)` distinct heavy blocks (the starter's
argument), and the light reads address the `Z0` light blocks. So `B_j = R_j` and `U_j = w·R_j`: every bit read is
an answer output. The answer is the concatenation of the read outputs, which is wiring.

#### III.4.3 Query: `G_Q = Q(m, D)`

This is the starter's query circuit, unchanged, on the low `rw` index wires of `s` (Part II §4.3). For `(18, 9)`,
`Q = 1,395`. Inputs above the starter's range (`s ≥ C`, so rank bits ≥ `C`) only add executions. A gate that is not
removable on the starter's executions stays non-removable on more of them.

#### III.4.4 Reconstruction: `G_R = G_pred(m, D) + 2·w·N_b + 3·(w − 1)`

The client circuits use two-input gates whose input negations are absorbed into truth tables. The builder layer
`LC` folds constants and one-input functions and never builds a NOT gate. The pieces are as follows.

1. **Split one-hot and `F`.** The range-aware decoder `DEC(G, ℓ_s)` of Part I §4 runs on the `ℓ_s` wires of `s`.
   Only its outputs `e_v`, `v ∈ [C, G)`, are used; gates that feed no used output are not part of the circuit.
   `[s ≥ C] = e_C ∨ e_{C+1} ∨ … ∨ e_{G−1}` is a chain of `2 Z0 − 1` OR gates, and `F = ¬[s ≥ C]` is a literal,
   absorbed by its consumers.
2. **`π_E`.** `π_∅ = 1`, `π_{{p}} = v_p`, and `π_E = π_{E∖max E} ∧ v_{max E}` for `|E| ≥ 2`, as in the starter:
   `Σ_{s=2..r} C(m, s)` ANDs.
3. **Weight thresholds.** For each server separately, `T_{j,E} = [|q_j ⊕ 1_E| ≥ D]` uses
   `[|q ⊕ 1_E| ≥ D] = U_{D+e} ∨ ⋁_{κ<e} (B^E_κ ∧ U_{D−e+2κ})`, with `e = |E|`, where:
   - `U_t = [|q| ≥ t]` is built by the counter recursion `U(p, k) = U(p−1, k) ∨ (U(p−1, k−1) ∧ q_{p−1})`;
   - `B^E_κ = [at most κ ones of q inside E]` is built by the recursion
     `L(i, k) = L(i−1, k) ∧ (¬q_{E_i} ∨ L(i−1, k−1))` over the elements of `E` in increasing order.

   *Proof of the identity.* Let `κ* = |q ∩ E|`, so `|q ⊕ 1_E| = |q| + e − 2κ*`. If `κ* = e`, the condition is
   `U_{D+e}`, and every other term needs `B^E_κ` with `κ < e = κ*`, which is false. If `κ* < e`, the term `κ = κ*`
   equals the condition. Every other true term implies it: `U_{D+e}` implies it because `D − e + 2κ* ≤ D + e`, and a
   term `κ ≥ κ*` implies it because `U_{D−e+2κ}` implies `U_{D−e+2κ*}`. ∎

   Identical sub-terms are shared by the builder: the `U` values per server, and the `B` values of sets with a common
   prefix.
4. **Final predicates.** `ρ_{j,∅} = T_{j,∅}` and `ρ_{j,E} = π_E ∧ T_{j,E}`: `2·(V(m, r) − 1)` ANDs.
5. **Accumulation, combination and selection.** For each of the `N_b` blocks: `w` ANDs with its predicate, and an
   XOR chain per bit within the finite-difference group and within the split group. The predicates are never
   constant: `1 ≤ D − r` and `D + r ≤ m`, so no threshold is constant, and the one-hot and `F` take both values.
   Then `out_t = SP_t ⊕ (F ∧ FD_t)` costs 2 gates per bit. The count is
   `w·(2·2V − 1) + w·(2·2Z0 − 1) + 2w = 2·w·N_b`. The starter's multiplexer tree adds `3·(w − 1)`.

For `(18, 9)`: `G_pred = 544,676`, consisting of:
- `214,592` decoder gates feeding the used outputs (of the full decoder's `263,312`);
- `213,523` ORs;
- `4,029` `π` ANDs;
- `2·52,219` threshold gates;
- `8,094` final ANDs.

`costs.gpred_count` builds this circuit and asserts that no gate is a NOT and no predicate is constant.
`costs.fdz_count_check` builds the whole reconstruction circuit at small `(m, D)` and record widths, and asserts
that its size equals `G_R`.

### III.5 No padding (rules §5)

1. **Stored bits.**
   - A heavy block `y` is read by the finite-difference read for `E = ∅` whenever `q_j = y`, and its bits are
     answer outputs.
   - Every light block is read on every execution (constant reads), and its bits are answer outputs.
2. **Message bits.**
   - Query bits: as in the starter.
   - The answer bits of the finite-difference read `E` are used by the client whenever `ρ_{j,E} = 1` and `F = 1`,
     which happens for suitable indices and coins.
   - The answer bits of light block `k` are used whenever `s = C + (j−1)·Z0 + k`.
   - A finite-difference answer block equals a light block only on executions where `q_j ⊕ 1_E` is light, not on
     every execution. Light blocks hold distinct records.
3. **Removable gates.** The client circuits have no dead gates (only gates feeding outputs are counted) and no NOT
   gates. The answer's NOT gates feed read addresses only. Exact single-gate output-level scans of the **joint**
   protocol circuit (§6) find no removable gate. The joint circuit consists of query, preprocessing, both answers
   with every read node expanded into an exempt multiplexer, and reconstruction. Its outputs are `q_2`, both
   answers and the output bit.
4. **Static duplicate reads.** The finite-difference reads are adaptive. They coincide with each other never (the
   starter's argument), and with a constant light read only on executions where the address is light. The constant
   reads have distinct constants.
5. **Error-only subcircuits.** None. Both errors are exactly zero.

### III.6 Cost script and small-case test (rules §8.5)

`costs.py` contains the following for Part III:
- `fdz_dims`, `fdz_counts`, `fdz_point` and `gpred_count`;
- the builders `LC`, `build_dec_l`, `build_thresholds`, `build_fdz_predicates` and `combine_accumulate`;
- `build_fdz_protocol(m, D, wp)`: the whole protocol as one circuit, at record width `wp` (a power of two; `wp = w`
  in the theorem, and the construction is identical for every record width). It contains the starter's query
  circuit, the starter's zeta transform with light blocks holding split records, both answers (read nodes expanded
  into multiplexers marked exempt and appended without merging), and the reconstruction.

The `small_case_test` mode runs the starter's unchanged tests of Part II (including its query-circuit branch
coverage, now also asserted for the listed instance `(18, 9)`), the Part I split tests, and the following
`fdz_small_case_test()` checks:
1. **Counts.** For `(m, D, wp) ∈ {(6,3,1), (6,3,2), (7,3,1), (7,3,2), (8,3,1)}` and, count-only, `(8,3,2)`,
   `(8,3,4)`, `(10,5,1)`, `(10,5,2)`, `(11,5,2)`, `(12,5,1)` and `(14,7,1)`: the reconstruction circuit's size equals
   `G_R`, and the preprocessing circuit's size equals `wp·Z(m, D)`, with light points constant zero.
2. **Whole protocol.** For the first five instances: the simulation over **every** index, **every** coin vector
   `z ∈ {0,1}^m`, the zero database, every unit vector and 8 random databases gives `out = x_i`. For fixed
   `(i, z)` the output is `GF(2)`-affine in `x`, so this is exhaustive over databases.
3. **Exact ODC scan.** For `(6, 3, 1)`, an exact single-gate output-level scan (`{0, 1, a, ¬a, b, ¬b}`) of the joint
   circuit, over every index, every coin vector, the zero database and every unit vector, finds no removable gate.
   For fixed `(i, z)`, outputs before and after any single replacement are affine in `x`, so these databases expose
   every output change and the scan is exact. Exempt multiplexer gates are not scanned; NOT gates feeding only read
   addresses are exempt by rules §5.
4. **Out-of-range ranks.** For every rank in `[C, 2^rw)`, the starter's query circuit outputs a vector of weight
   exactly `D`, for `(18, 9)`, `(6, 3)` and `(7, 3)`. So on split records the finite-difference part still computes
   a genuine data bit, and `F` matters on every index.

Offline, I also scanned `(6,3,2)` exactly with the same scanner, and ran the challenge's shipped
`checkers/odc_scan.py` (`scan_circuit_odc`) on `(6,3,1)`, `(6,3,2)` and `(7,3,1)`. For that run, index and data
wires were scanned inputs, `z` the coin wires, all databases zero or unit vectors, and the read multiplexers and the
read-address NOT gates exempt. It reports 0 const-, 0 input-wire- and 0 NOT-removable gates on all three.

**Design note.** An earlier version computed `F` as `e_0 ∨ … ∨ e_{C−1}`. The scan found that replacing one
`e_v` by its decoder group indicator left `F` unchanged, a genuine single-gate redundancy. Computing
`F = ¬(e_C ∨ … ∨ e_{G−1})` from the split one-hots, which are also used as block predicates, and applying `F` only
in the per-bit combination, removed it.

### III.7 Relation to published work

The finite-difference scheme is Henzinger and Ragavan's (EUROCRYPT 2026), in the challenge starter's exact-circuit
form (Part II). Split download is the trivial two-server scheme with a client selector (Part I). New here:
- storing split-download records in the blocks that the finite-difference structure leaves identically zero;
- the client's weight predicate, which drops those blocks from the finite-difference reconstruction;
- the combination `SP ⊕ (F ∧ FD)`;
- the exact counts.

No new mathematical claim is made beyond this construction and its accounting.


## Part IV. The nominated direct sum at n = 10^19 (rules §5.3)

`(X, a, Y, b) = (FDZ(18, 9), 1,164,153,218, SPLIT(2,313,682,944), 1)`. Here `a·n_X + N_Y = 1,164,153,218·8,589,934,592 +
2,313,682,944 = 10^19` exactly. `costs.py` lists it in `NOMINATIONS` / `nominations()` and prints it in its `size` output.

Both parts are perfect, so the error bounds add to `0`. The direct-sum quantities are those of rules §5.3:
- `S_j = a·w·2^18 + N_Y/2`;
- `R_j = a·110,810 + N_Y/(2w)`;
- `G_A,j = 18a`;
- `G_P,j = a·31,485,394,944`;
- `C_q,j = 18` and `C_a,j = a·3,631,022,080 + N_Y/2`;
- `L` is given by the formula of rules §5.3 with the reference circuits `D`, `E` and `Sel`.

The protected checker `depir_point` reproduces these exact values from the two native points (conversion
`direct_sum`):

    W = 4,227,066,061,172,652,836     S = 9,999,999,998,843,158,528
    C = 4,227,066,040,217,894,930     L = 16,909,012,688,107,828,735     P = 46,653,823,842,901,688,320

`S ≤ n` holds: `S = n − 1,156,841,472`. `W` is 15.46% below `n/2 = 5·10^18`, the `W` of
split download (`S = n/2`, my submission `72e17761`).
