# FDH: half-cube finite differences (m = 2D − 1) for storage-budget W records at n = 10^19

> Written against `rules.md` revision 6.4, sections 2 to 8. This submission states three theorems and four direct
> sums:
> - **Part I** is the split-download scheme `SPLIT(N, l)`, restated in full from my earlier submission `72e17761`.
> - **Part II** is the challenge starter's finite-difference theorem, restated verbatim except its native-point list
>   (§II.6 is replaced: the starter's 31 instances are not native points of this submission). Its code is unchanged
>   in `costs.py`, apart from that list, which is now `PARAMS` / `starter_native_points()`.
> - **Part III** is new: **FDH(D)**, the starter's finite-difference scheme at `m = 2D − 1`, storing only the heavy
>   points.
>   - When `m = 2D − 1`, exactly one of `y` and `¬y` has weight `≥ D`.
>   - Each server stores `f(y)` only for the heavy points (the light ones are identically zero), in `2^(m−1)`
>     blocks addressed by `α(y)`, which identifies `y` with `¬y`. That halves the starter's storage, and the address
>     costs `2(m − 1)` answer gates.
>   - A read landing on a light point returns the complement's block, and the client drops it with weight
>     predicates.
>   - Reads, communication and the FD identity are unchanged.
> - **Part IV** nominates four direct sums, for the storage budgets `n`, `1.1n`, `2n` and `4n`. It also tabulates the
>   copies of the eight native FDH points, which reach `S` between `3.2n` and `4.6n`.
>
> Within each part, "§k" refers to that part's own section `k`; "rules §k" refers to `rules.md`. `costs.py`
> evaluates all three theorems and the nominations.

## Headline candidates

| Budget | `(X, a, Y, b)` | `W` | `S` | `C` | `L` | `P` |
|---|---|---|---|---|---|---|
| `S ≤ 1n` | `(FDH(11), 174,942,377, SPLIT(7,978,051,364,587,700,224), 1)` | `4,148,939,838,730,361,448` | `9,999,999,985,489,870,848` | `4,148,939,831,732,666,389` | `16,595,912,379,080,731,387` | `53,879,282,331,110,801,408` |
| `S ≤ 1.1n` | `(FDH(11), 209,930,853, SPLIT(7,573,661,630,570,561,536), 1)` | `3,978,727,803,557,552,072` | `10,999,999,999,736,348,672` | `3,978,727,795,160,317,973` | `15,915,094,841,431,531,371` | `63,655,138,964,974,272,512` |
| `S ≤ 2n` | `(FDH(11), 524,827,132, SPLIT(3,934,154,082,205,302,784), 1)` | `2,446,819,511,326,281,568` | `19,999,999,985,050,451,968` | `2,446,819,490,333,196,309` | `9,787,737,099,564,941,176` | `151,637,847,272,734,588,928` |
| `S ≤ 4n` | `(FDH(21), 641, FDH(19), 7,507)` | `76,827,442,511,153,064` | `39,998,720,090,491,060,224` | `76,827,442,510,561,358` | `307,439,352,309,185,584` | `644,854,909,577,759,031,296` |

**Why it helps.** `FDH(D)` stores `2^(m−1)/C(m, D)` bits per data bit:
- about 2.97 at `D = 11`;
- about 4.08 at `D = 21`.

This is half of what storing the full cube `(0, 1)^m` would take. It reads only `V(m, r)/C(m, D)` blocks per record:
- 0.079 at `D = 11`;
- 0.0059 at `D = 21`.

Split download (0.5 per bit, storage 0.5) fills the rest of each budget at `n`, `1.1n` and `2n`. At `4n`, two FDH
instances fit on their own.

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

**Listed points (Part I).** Three split-download points are listed, the split parts of the nominated direct
sums (Part IV). `l = best_l(N)` is the smallest `l` minimising `G_SEL(N, l)`. Each `N` is a multiple of `2w`, so
`h_1 = h_2 = N/2`, `R_j = B_j = N/(2w)`, and the last block is full:

| `N` | `l` | `ℓ(N)` | `G` | `dec(G, ℓ − l)` | `S_j = U_j = C_a,j = N/2` | `R_j = B_j` | `G_R = G_SEL(N, l)` |
|---|---|---|---|---|---|---|---|
| `3,934,154,082,205,302,784` | 30 | 62 | `3,663,966,509` | `3,664,089,130` | `1,967,077,041,102,651,392` | `60,030,427,279,744` | `7,868,308,170,222,178,343` |
| `7,573,661,630,570,561,536` | 31 | 63 | `3,526,761,025` | `3,526,881,545` | `3,786,830,815,285,280,768` | `115,564,905,251,626` | `15,147,323,268,962,971,910` |
| `7,978,051,364,587,700,224` | 31 | 63 | `3,715,069,669` | `3,715,193,073` | `3,989,025,682,293,850,112` | `121,735,402,902,034` | `15,956,102,737,185,560,814` |

For these points, `G_A,j = G_P,j = C_q,j = G_Q = 0`, and both error bounds are perfect.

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

Branch coverage: the three listed constructions' decoders together use the base case `k = 1` 96 times, the fold F1 0 time(s), the fold F2 0 time(s),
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


## Part II. Finite differences (the challenge starter's theorem, restated verbatim; §II.6 replaced)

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

### II.6 Native points (editorial replacement for this submission)

*This section replaces the starter's section 6; everything else in Part II is verbatim.*

The starter listed 31 instances `(m, D)`. **This submission does not list them as native points.** `costs.py` keeps
them only as:
- `PARAMS`, the coverage target that the starter's query-circuit tests (`branch_coverage_report`) assert against,
  unchanged;
- `starter_native_points()`, for reference.

This submission's native points are exactly the eleven that `native_points()` and `all_native_points()` return and
that the `size` mode emits: three `SPLIT(N)` points (Part I) and `FDH(D)` for `D = 11, 13, 15, 17, 19, 21, 23, 25`
(Part III). Its
nominated direct sums are in Part IV. Part II is restated because Part III reuses its query circuit, its
zeta-transform preprocessing and its finite-difference identity.

### II.7 Relation to published work

- **Source.** The protocol is Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and
  Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008): Construction 3.1 / Fig. 3 with Theorem 3.8 for odd `D`,
  binary field, truth-table storage, with `w` copies sharing one query as in the authors' record implementation.
- **What is new here.** The block layout (one 4 KiB record per evaluation point), the explicit circuits and their
  exact gate counts, and the parameter choices. No new mathematical claim is made.
- **Known improvements, deliberately not claimed.** A cheaper client (about 25% fewer reconstruction gates in the
  project's cube lane), shared heterogeneous Hasse tables (the wy lane, 21–24% fewer `W` within `16n` from `10^12`),
  and answering with a basis of the ball values. These are left to solvers.


## Part III. FDH(D): half-cube finite differences, m = 2D − 1

Notation as in Part II: `w = 32768`; `V(m, t) = Σ_{s ≤ t} C(m, s)`; `f_c` is the homogeneous degree-`D` multilinear
polynomial of copy `c`, whose coefficients are the database bits (Part II §1); `f(y)` is the `w`-bit block
`(f_0(y), …, f_{w−1}(y))`. For `y ∈ {0,1}^m`, `|y|` is its weight. A point is **heavy** if `|y| ≥ D` and
**light** otherwise. Every set `E ⊆ [m]` is identified with its indicator `1_E`.

### III.0 The theorem

**Theorem.** Let `D` be an odd integer with `D ≥ 7`, and put `m = 2D − 1` and `r = (D − 1)/2`. There is a
two-server PIR scheme `FDH(D)` for databases of `n0 = w·C(m, D)` bits, with perfect correctness and perfect
privacy. For each server `j ∈ {1, 2}` (both identical), its circuits have:

| Quantity | Value |
|---|---|
| `S_j` | `w·2^(m−1)` |
| `R_j = B_j` | `V(m, r)` |
| `U_j = C_a,j` | `w·V(m, r)` |
| `G_A,j` | `2·(m − 1)` |
| `G_P,j` | `w·Z(m, D)` (the starter's `Z`, Part II §0) |
| `C_q,j` | `m` |

and, for the client,

    G_Q = Q(m, D)                                 (the starter's query circuit, Part II §4.3, at m = 2D − 1),
    G_R = G_pred(D) + w·(4·V(m, r) − 1) + 3·(w − 1),
    G_pred(D) = 2·cnt_U(D) + Σ_{e=2..r} (C(m, e) − 1)·2(e − 1) + 4·Σ_{e=1..r} e·C(m, e)
                + Σ_{e=2..r} C(m, e) + 2·(V(m, r) − 1),

where:
- `cnt_U(D)` is the number of gates of the counter network of §4.4 (step 1);
- `Q(m, D)` is the size of the starter's query circuit.

Both are procedure-defined counts (rules §8), computed exactly by `costs.counter_count` and `costs.Q`.

**Listed instances.**

| `D` | `m` | `r` | `C(m, D)` | `n0 = w·C(m, D)` | `S_j = w·2^(m−1)` | `R_j = V(m, r)` | `G_A,j` | `G_P,j` | `G_Q` | `G_R` |
|---|---|---|---|---|---|---|---|---|---|---|
| 11 | 21 | 5 | `352,716` | `11,557,797,888` | `34,359,738,368` | `27,896` | 40 | `250,821,345,280` | `2,235` | `3,657,259,335` |
| 13 | 25 | 6 | `5,200,300` | `170,403,430,400` | `549,755,813,888` | `245,506` | 48 | `4,931,580,985,344` | `3,745` | `32,187,592,721` |
| 15 | 29 | 7 | `77,558,760` | `2,541,445,447,680` | `8,796,093,022,208` | `2,182,396` | 56 | `93,819,713,617,920` | `5,765` | `286,140,114,769` |
| 17 | 33 | 8 | `1,166,803,110` | `38,233,804,308,480` | `140,737,488,355,328` | `19,548,046` | 64 | `1,742,562,628,796,416` | `8,613` | `2,563,115,045,511` |
| 19 | 37 | 9 | `17,672,631,900` | `579,096,802,099,200` | `2,251,799,813,685,248` | `176,142,312` | 72 | `31,781,357,220,134,912` | `12,286` | `23,096,603,221,091` |
| 21 | 41 | 10 | `269,128,937,220` | `8,818,817,014,824,960` | `36,028,797,018,963,968` | `1,594,831,736` | 80 | `571,409,580,086,919,168` | `16,781` | `209,131,282,259,593` |
| 23 | 45 | 11 | `4,116,715,363,800` | `134,896,529,040,998,400` | `576,460,752,303,423,488` | `14,497,410,186` | 88 | `10,155,977,135,035,777,024` | `22,117` | `1,901,140,834,970,721` |
| 25 | 49 | 12 | `63,205,303,218,876` | `2,071,111,375,876,128,768` | `9,223,372,036,854,775,808` | `132,224,930,146` | 96 | `178,806,516,524,466,176,000` | `28,592` | `17,340,314,059,260,803` |

For all three, `U_j = C_a,j = w·R_j`, `B_j = R_j`, `C_q,j = m`, and the native
`W = w·V(m, r) + 2(m − 1)`.

### III.1 The scheme

**The half-cube map.** For `y ∈ {0,1}^m`:
- `|y| + |¬y| = m = 2D − 1`, so **exactly one of `y`, `¬y` is heavy**;
- define `α(y) ∈ [0, 2^(m−1))` as the integer whose bit `i < m − 1` is `y_i ⊕ ¬y_{m−1}`. Equivalently, `α(y)` is the
  low `m − 1` bits of whichever of `y`, `¬y` has top bit 1.

Then `α(y) = α(¬y)`, and `α` maps the heavy points bijectively onto `[0, 2^(m−1))`:
- *injective:* `α(y) = α(y')` forces `y' ∈ {y, ¬y}`, and only one of these is heavy;
- *counting:* there are exactly `2^(m−1)` heavy points.

**Index.** The index `i ∈ [n0]` arrives on `15 + ⌈log₂ C(m, D)⌉` wires. The low 15 wires are the copy number
`c = i mod w`; the others are the rank `s = ⌊i / w⌋`. The rank names the `s`-th `D`-subset `S ⊆ [m]` in colex order,
exactly as in the starter, and `x_i = a^c_S`.

**Data structure and preprocessing.** Each server runs the starter's zeta-transform circuit (Part II §4.1) on the
database and keeps only the heavy outputs: block `α(y)` holds `f(y)` for every heavy `y`. So `S_j = w·2^(m−1)`, half of the full cube. Light points are identically zero (every monomial has
degree `D`), and the starter's circuit already keeps them as constant 0.

**Query.** This is exactly the starter's query circuit `build_query(m, D)` (§4.3 below). On the rank wires it outputs
`v = 1_S` and `q_2 = z ⊕ v`, with `z ∈ {0,1}^m` uniform coins. The client sends `q_1 = z` and `q_2`, and keeps as
state the index, `z`, `v` and `q_2`. These are all circuit wires; no negated literal is passed as a state bit.

**Answer.** Server `j` receives `q = q_j`. It computes `t_i = XNOR(q_i, q_{m−1})` for `i < m − 1` (`m − 1` gates) and
`¬t_i` (`m − 1` NOT gates, each feeding only read addresses). Then, for every `E ⊆ [m]` with `|E| ≤ r`, in the
starter's order, it reads the block at the address whose bit `i` is `t_i ⊕ [i ∈ E] ⊕ [m−1 ∈ E]`, a literal of `t_i`.

*This address is `α(q ⊕ 1_E)`.* Let `u = q ⊕ 1_E`, so `u_i = q_i ⊕ [i ∈ E]`. Then
`t_i ⊕ [i ∈ E] ⊕ [m−1 ∈ E] = q_i ⊕ q_{m−1} ⊕ 1 ⊕ [i ∈ E] ⊕ [m−1 ∈ E] = u_i ⊕ ¬u_{m−1}`, which is bit `i` of `α(u)`. ∎

So the read returns `f(u)` if `u` is heavy, and `f(¬u)` if `u` is light. The answer is the concatenation of the
`V(m, r)` blocks.

**Reconstruction.** For every server `j` and listed `E`, the client computes the predicate
`ρ_{j,E} = [E ⊆ S] ∧ [|q_j ⊕ 1_E| ≥ D]` (§4.4). It outputs bit `c` of
`⊕_{j,E} ρ_{j,E} · (block E of server j)`, selected by the starter's multiplexer tree on the 15 copy wires.

### III.2 Correctness

**Lemma 1 (finite differences).** For every `z ∈ {0,1}^m` and every `D`-set `S`: `a_S = ⊕_{U ⊆ S} f(z ⊕ 1_U)`.

*Proof.* `f(y) = ⊕_{|T| = D} a_T ∏_{t ∈ T} y_t`, so the right side is `⊕_T a_T ⊕_{U ⊆ S} ∏_{t ∈ T} (z_t ⊕ [t ∈ U])`.
- If `T ≠ S`, pick `t' ∈ S ∖ T` (possible since `|T| = |S|`). The involution `U ↦ U Δ {t'}` preserves the product,
  so the inner sum is 0.
- If `T = S`, the inner sum factorises as `∏_{t ∈ S} (z_t ⊕ (z_t ⊕ 1)) = 1`. ∎

No relation between `m` and `D` is used.

**Lemma 2 (split between the servers).** Since `|S| = 2r + 1`, every `U ⊆ S` has exactly one of:
- `|U| ≤ r`: the term is `f(q_1 ⊕ 1_U)` with `E = U ⊆ S`;
- `|S ∖ U| ≤ r`: then `z ⊕ 1_U = q_2 ⊕ 1_{S∖U}`, so the term is `f(q_2 ⊕ 1_E)` with `E = S ∖ U ⊆ S`.

Hence `a_S = ⊕_{j} ⊕_{E ⊆ S, |E| ≤ r} f(q_j ⊕ 1_E)`, each listed pair `(j, E)` with `E ⊆ S` appearing exactly once.
Terms at light points are zero.

**Theorem (correctness).** The client's sum keeps the pairs with `E ⊆ S` and `q_j ⊕ 1_E` heavy (that is, `ρ = 1`). For
those, the block read is `f(q_j ⊕ 1_E)` (§III.1). The dropped pairs are those with `E ⊄ S` (not in Lemma 2) or with a
light point (zero in Lemma 2). So the sum equals `a_S` copy by copy, and the output is `a^c_S = x_i` for every
database, index and coin vector: `ε_c = 0`. (This needs `ρ_{j,E}` to be correct when `E ⊆ S`; it may take any value
when `E ⊄ S`, since it is then masked by `[E ⊆ S]`.)

### III.3 Privacy

Server `j` sees `q_j` and nothing else that depends on the index. The addresses and the answer are fixed functions of
`q_j` and of its own structure. `q_1 = z` is uniform; for every fixed `v`, `q_2 = z ⊕ v` is uniform. So each server's
view has the same distribution for every index: `ε_p = 0`.

### III.4 Circuits and exact counts

#### III.4.1 Preprocessing: `G_P,j = w·Z(m, D)`, `S_j = w·2^(m−1)`

The circuit is the starter's zeta transform: coordinate `p = 0, …, m−1` in turn, `F(y) ← F(y) ⊕ F(y ⊕ e_p)` for
`y_p = 1`, starting from the coefficients at the `D`-sets and constant 0 elsewhere.

Write `h = |y ∩ {p+1..m−1}|` and `b = |y ∩ {0..p−1}|`. Before stage `p`:
- `F(y)` (with `y_p = 1`) is non-constant iff `h + 1 ≤ D ≤ h + 1 + b`;
- `F(y ⊕ e_p)` is non-constant iff `h ≤ D ≤ h + b`.

So the stage-`p` XOR at `y` is a gate exactly when `h + 1 ≤ D ≤ h + b`; otherwise it is a wire or a constant. Put
`t = h + 1 ∈ [1, min(D, m − p)]`. There are `C(m − p − 1, t − 1)` high parts and `2^p − V(p, D − t)` low parts of
weight `≥ D − t + 1`. This is the starter's `Z(m, D)` for every `D ≤ m`; the derivation does not use `D ≤ m/2`.

Such a gate's value flows through wires and gates to `f(y)`, and `|y| = h + 1 + b ≥ D + 1`, so `y` is heavy and
stored: every gate feeds a stored output. Light outputs are constant 0. `costs.fdh_count_check` builds this circuit at
`(m, D, record width) ∈ {(5,3,1), (5,3,2), (9,5,1), (9,5,2), (13,7,1), (13,7,2)}` and asserts:
- light points are constant zero;
- exactly `2^(m−1)` heavy outputs;
- size `= wp·Z(m, D)`.

#### III.4.2 Answer: `G_A,j = 2(m − 1)`, `R_j = B_j = V(m, r)`, `U_j = C_a,j = w·V(m, r)`

The answer circuit has `m − 1` XNOR gates `t_i` and `m − 1` NOT gates `¬t_i`. Each `¬t_i` is used (by `E = {i}`, since
`r ≥ 1`), and the NOT gates feed only read addresses (rules §5 exemption). The `V(m, r)` read nodes take their
addresses as literals of `t` (computed offset, base 0).

**Distinct addresses on every execution.** For `E ≠ E'`, `α(q ⊕ 1_E) = α(q ⊕ 1_{E'})` would need
`q ⊕ 1_{E'} = ¬(q ⊕ 1_E)`, that is, `|E Δ E'| = m`. But `|E Δ E'| ≤ 2r < m`. So `B_j = R_j = V(m, r)` on every
execution, every bit read is an answer output, and `U_j = C_a,j = w·V(m, r)`.

`costs.fdh_count_check` builds the address circuit and asserts:
- its size is `2(m − 1)`;
- at `m ≤ 9`, for every `q` and every `E`, the address equals `α(q ⊕ 1_E)`.

#### III.4.3 Query: `G_Q = Q(m, D)`

This is the starter's `build_query(m, D)`, unchanged, at `m = 2D − 1`.

*Correctness.* The starter proves it by the whole-range simulation invariant (I1)–(I3) of Part II §4.3. In that text
the hypothesis `D ≤ m/2` is invoked to characterise when Rule 5b fires. Rule 5b needs `0 ∉ dom(I)` and `p ≤ 4`, and
`0 ∉ dom(I)` at step `p` means all `D` elements cannot fit above `p`, that is, `p ≥ m − D`. For `m = 2D − 1` and
`D ≥ 7`, `m − D = D − 1 ≥ 6 > 4`, so Rule 5b never fires: the invariant's generic case (`r5b_fired = False`) applies at
every step.

This is the reason the theorem starts at `D = 7`: at `(5, 3)` and `(9, 5)` the circuit is correct (exhaustively
checked) but has 3 and 1 removable gates. Mechanical checks:
1. `costs.fdh_query_tests` runs the starter's own `small_case_test` at `(13, 7)`: invariant (I1)–(I3) on every rank
   and step, and every rank × every coin vector.
2. The starter's `branch_coverage_report` asserts that every unrank branch fired by the listed instances
   `(2D − 1, D)`, `D = 11, 13, …, 25`, fires in the starter's exhaustive cases.
3. Offline, the same `small_case_test` passes at `(17, 9)` (108,336,250,880 (input, output-wire) pairs checked, invariant asserted on every rank and step, 123 s).

*No padding.* An exact single-gate scan of `build_query(13, 7)` over every rank (with `z = 0` and `z = 1…1`; every
unrank gate depends on the rank only, and `q_2 = z ⊕ v`) finds no removable gate (sandbox test). The same scan at
`(17, 9)` (offline) also finds none.

#### III.4.4 Reconstruction: `G_R = G_pred(D) + w·(4V(m, r) − 1) + 3(w − 1)`

All client gates are two-input gates; input negations are absorbed into truth tables by the builder `LC`, which
never builds a NOT gate.

1. **Weight counters.** For `x ∈ {z, q_2}`, `U_t(x) = [|x| ≥ t]` for `t ∈ [D − r, D + r]` is built by the recursion
   `U(p, k) = U(p−1, k) ∨ (U(p−1, k−1) ∧ x_{p−1})`, with `U(p, k) = 1` for `k ≤ 0` and `0` for `k > p` folded. Only
   the needed `(p, k)` are built: `cnt_U(D)` gates per vector, procedure-defined by `costs.counter_count` (it builds
   the network; `O(m²)` gates, so it is built even at the listed sizes). Thresholds lie in `[D − r, D + r] ⊆ [1, m]`,
   so no `U_t` is constant.

   `costs.fdh_counter_test` checks this network against its specification `U_t = [|x| ≥ t]`:
   - **exhaustively** over every `x ∈ {0,1}^m` for `m = 5, 9, 13, 17`;
   - at every listed `m = 21, 25, …, 49`, on 2,048 random inputs plus one input of every weight.

   It also asserts that the network size equals `cnt_U(D)`.
2. **Intersection counts, shared by both servers.** `L(E, κ) = [|z ∩ E| ≤ κ]` for every listed `E ≠ ∅` and
   `0 ≤ κ < |E|`, by `L(E, κ) = L(E', κ) ∧ (¬z_p ∨ L(E', κ − 1))` with `p = max E` and `E' = E ∖ {p}`, folded at
   `κ ≥ |E'|` (value 1) and `κ < 0` (value 0):
   - `|E| = 1`: `L = ¬z_p`, a literal;
   - `|E| = e ≥ 2`: `κ = 0` and `κ = e − 1` cost 1 gate each, and other `κ` cost 2, so `2(e − 1)` gates;
   - **prefix sets** `E = {0, …, e−1}`, `e ≥ 2`: `L(E, κ) = ¬U(e, κ + 1)`, an existing wire of the `z` counter network
     (all `U(e, k)`, `k ≤ e ≤ r`, are built there). These sets reuse it and build no gate. Building them separately
     would duplicate a counter wire up to negation (rules §5 kind 3).

   Total: `Σ_{e=2..r} (C(m, e) − 1)·2(e − 1)`.
3. **Thresholds.** With `e = |E|` and `k = |z ∩ E|`:
   - `T_{1,E} = U_{D+e}(z) ∨ ⋁_{κ<e} (L(E, κ) ∧ U_{D−e+2κ}(z))`. This equals `[|z ⊕ 1_E| ≥ D]` for **every** `z`
     (`|z ⊕ 1_E| = |z| + e − 2k`; the term `κ = k` is the condition when `k < e`, and every other true term implies
     it).
   - `T_{2,E} = U_{D+e}(q_2) ∨ ⋁_{κ=1..e} (¬L(E, κ − 1) ∧ U_{D+e−2κ}(q_2))`. When `E ⊆ S`, `q_2 ∩ E = E ∖ z`, so
     `|q_2 ⊕ 1_E| = |q_2| − e + 2k`. The term `κ = k` is exactly the condition (`¬L(E, k − 1) = [k ≥ k]`, and
     `κ = 0` is the leading term), and every term implies it. So `T_{2,E} = [|q_2 ⊕ 1_E| ≥ D]` whenever `E ⊆ S`, which
     is all that §III.2 needs.

   Each costs `2e` gates (`e` ANDs and `e` ORs; `T_{j,∅} = U_D` is a wire): `4·Σ_{e=1..r} e·C(m, e)`.
4. **`π_E = [E ⊆ S]`**: `π_{{p}} = v_p` and `π_E = π_{E'} ∧ v_{max E}`: `Σ_{e=2..r} C(m, e)` ANDs (the starter's).
5. **`ρ_{j,E} = π_E ∧ T_{j,E}`** for `E ≠ ∅`, and `ρ_{j,∅} = T_{j,∅}`: `2(V(m, r) − 1)` ANDs. No `ρ` is constant.
6. **Accumulation.** For each of the `2V(m, r)` blocks, `w` ANDs with its predicate, plus XOR chains over all blocks:
   `w·(2·2V − 1) = w·(4V − 1)`. No predicate is constant, so no AND folds (the starter has `4V − 3` because its
   `ρ_{j,∅} = 1`).
7. **Selection.** The starter's multiplexer tree: `3(w − 1)`.

`costs.fdh_gpred` evaluates the closed form. `costs.fdh_count_check` builds the predicate circuit and the whole
reconstruction circuit at `D ∈ {3, 5, 7, 9, 11}` (record widths up to 2), and asserts:
- the sizes equal `G_pred(D)` and `G_R`;
- there is no NOT gate;
- no predicate is constant.

For the listed instances:

| `D` | `cnt_U` | `L` | `T_1, T_2` | `π` | `ρ` | `G_pred` |
|---|---|---|---|---|---|---|
| 11 | 370 | `204,422` | `520,464` | `27,874` | `55,790` | `809,290` |
| 13 | 528 | `2,281,710` | `5,545,500` | `245,480` | `491,010` | `8,564,756` |
| 15 | 714 | `24,587,492` | `57,904,648` | `2,182,366` | `4,364,790` | `89,040,724` |
| 17 | 928 | `258,885,472` | `595,963,236` | `19,548,012` | `39,096,090` | `913,494,666` |
| 19 | 1170 | `2,681,679,490` | `6,067,928,368` | `176,142,274` | `352,284,622` | `9,278,037,094` |
| 21 | 1440 | `27,444,355,968` | `61,268,039,056` | `1,594,831,694` | `3,189,663,470` | `93,496,893,068` |
| 23 | 1738 | `278,268,376,950` | `614,526,394,860` | `14,497,410,140` | `28,994,820,370` | `936,287,005,796` |
| 25 | 2064 | `2,800,813,527,800` | `6,130,526,776,444` | `132,224,930,096` | `264,449,860,290` | `9,328,015,098,758` |

### III.5 No padding (rules §5)

1. **Stored bits.** Every block `α(y)` (`y` heavy) is read by `E = ∅` whenever `q_1 = z = y`. Then
   `ρ_{1,∅} = [|z| ≥ D] = 1`, so its `w` bits feed the client's ANDs, and every one of them influences the output for
   some index (copy `c`) and database.
2. **Message bits.**
   - Each query bit feeds the address logic.
   - Answer block `E` of server `j` is used whenever `ρ_{j,E} = 1`, which occurs (for example, `S ⊇ E` and suitable
     `z`).
   - No answer bit equals another on every execution. Distinct heavy points `y ≠ y'` have distinct `f(y)`, `f(y')` as
     linear forms in the database: some `D`-set `T ⊆ y` meets `y ∖ y'` when `y ⊄ y'`. The reads have distinct
     addresses (§4.2), and bits of different copies are different database bits.
3. **Removable gates.** No dead gates (only output-reachable gates are counted), and no NOT gates in the client.
   Exhaustive scans: §III.6.
4. **Static duplicate reads.** None: the addresses differ on every execution (§4.2).
5. **Error-only subcircuits.** None (perfect scheme).

### III.6 Small-case test and scans (rules §8.5)

`costs.py` `small_case_test` runs:
- the starter's unchanged query tests (Part II);
- the Part I split tests;
- `fdh_query_tests()` (§4.3);
- `fdh_small_case_test()`.

`fdh_small_case_test()` checks, in order:
1. **Counts.** `fdh_count_check` at `(D, wp) ∈ {(3,1), (3,2), (5,1), (5,2), (7,1), (7,2)}` with preprocessing, and at
   `{(9,1), (9,2), (11,1)}` for the client and answer circuits.
2. **Whole joint protocol circuit**, at `D = 3`, `wp ∈ {1, 2, 4}`: query, preprocessing, both answers with read nodes
   expanded into exempt multiplexers, and reconstruction. Checked on every index, every coin vector, the zero
   database, every unit vector and 8 random databases; by `GF(2)`-affinity in `x` this is exhaustive.
3. **Exact joint ODC scan** at `(3, 1)` and `(3, 2)`: every index, every coin vector, zero and unit databases. It
   finds no removable gate. The query gates are set aside there: `D = 3` is below the theorem's range, and the
   starter's unrank at `(5, 3)` is the one with removable gates.
4. **Functional protocol runs at `D ∈ {5, 7, 9}` (`r = 2, 3, 4`)**, with the separately built circuits composed by
   table-lookup reads at the computed addresses:
   - `(5, 2)`: every index × 8 coin vectors;
   - `(7, 1)`: every index × 2 coin vectors;
   - `(7, 2)`: 1,500 random (index, coins);
   - `(9, 1)`: 1,500 random (index, coins), preprocessing values from a reference zeta transform.

   Each uses 4 random databases. The output is `x_i` on every lane.
5. **Predicate function tests.** Every `ρ_{j,E}` equals its definition `[E ⊆ S] ∧ [|q_j ⊕ 1_E| ≥ D]`:
   - **exhaustively** over every `(S, z)` at `D = 3` and `D = 5`;
   - on 192 and 128 random `(S, z)` at `D = 9` and `D = 11` (`r = 4, 5`; sets of sizes 0–5).
6. **Counter network** (the procedure-defined `cnt_U`, §4.4 step 1): exhaustive at `m = 5, 9, 13, 17`, and random
   plus every weight class at every listed `m = 21, 25, …, 49`, against `[|x| ≥ t]`. The network size equals
   `counter_count(D)`.
7. **Scans.**
   - query `(13, 7)` exact (§4.3);
   - preprocessing `(9, 5)` and `(13, 7)` exact, with stored bits as outputs over unit databases (linear, so exact);
   - predicate circuit at `D = 5`: exact single-gate scan over every `(S, z)`, with outputs `ρ` (no removable gate);
   - **functional-duplicate check** at `D = 5` over every `(S, z)`: no gate equals a constant, or another gate or
     state wire up to negation (rules §5 kind 3, wire comparison).

The builder's control flow for sets of size `e ≥ 3` is the same for every `e` (branches `κ = 0`, `0 < κ < e − 1`,
`κ = e − 1`, prefix or not), and `D = 7, 9, 11` exercise all of them. The functional tests cover set sizes up to 5.

**Offline** (scripts in the note, not in the sandbox time budget):
- exact predicate scan at `D = 7` over every `(S, z)` (all `1,716 × 8,192` lanes; witness per (gate, replacement)
  pair across batches): every (gate, replacement) pair of the 6,796-gate predicate circuit has a witness, so no gate is removable (60 s);
- functional-duplicate check at `D = 7` over every `(S, z)`: no constant gate and no two gates or state wires equal up to negation (30 s);
- the challenge's shipped `checkers/odc_scan.py` on the `D = 3` joint circuits: 0 const-, 0 input-wire- and 0
  NOT-removable gates (read multiplexers, read-address NOTs and the below-range query gates exempt);
- output-level lane scans of the full reconstruction at `(7, 1)` and `(7, 2)`: iterating fresh random lanes (all indices x 2 coin vectors per round at (7, 1); 1,500 random lanes per round at (7, 2)) until every (gate, replacement) pair had a witness lane: converged after 18 rounds (61,776 lanes) and 30 rounds (45,000 lanes), so no reconstruction gate is removable at the output level.

### III.7 Relation to published work

The finite-difference scheme is Henzinger and Ragavan's (EUROCRYPT 2026), in the challenge starter's exact-circuit
form (Part II). New here:
- the choice `m = 2D − 1`, where heavy points and complement pairs correspond one-to-one, so only `2^(m−1)` blocks are
  stored, addressed by `α` with `2(m − 1)` answer gates;
- the client-side weight predicates that drop the reads landing on light points;
- the exact counts.

The finite-difference identity itself is the standard one (Lemma 1). No optimality is claimed.


## Part IV. The nominated direct sums at n = 10^19 (rules §5.3)

`costs.py` lists four nominations in `NOMINATIONS` / `nominations()` and prints them in its `size` output. Each
has `a·n_X + b·n_Y ≥ 10^19`; the three FDH + split sums have exact equality. All parts are perfect, so the
privacy errors add to `0`. The quantities are those of rules §5.3 (per-server sums with copy alignment; `L`
uses the reference circuits `D`, `E` and `Sel`). The protected checker `depir_point` reproduces each row
exactly from the native points:

| Budget | `(X, a, Y, b)` | `W` | `S` | `C` | `L` | `P` |
|---|---|---|---|---|---|---|
| `S ≤ 1n` | `(FDH(11), 174,942,377, SPLIT(7,978,051,364,587,700,224), 1)` | `4,148,939,838,730,361,448` | `9,999,999,985,489,870,848` | `4,148,939,831,732,666,389` | `16,595,912,379,080,731,387` | `53,879,282,331,110,801,408` |
| `S ≤ 1.1n` | `(FDH(11), 209,930,853, SPLIT(7,573,661,630,570,561,536), 1)` | `3,978,727,803,557,552,072` | `10,999,999,999,736,348,672` | `3,978,727,795,160,317,973` | `15,915,094,841,431,531,371` | `63,655,138,964,974,272,512` |
| `S ≤ 2n` | `(FDH(11), 524,827,132, SPLIT(3,934,154,082,205,302,784), 1)` | `2,446,819,511,326,281,568` | `19,999,999,985,050,451,968` | `2,446,819,490,333,196,309` | `9,787,737,099,564,941,176` | `151,637,847,272,734,588,928` |
| `S ≤ 4n` | `(FDH(21), 641, FDH(19), 7,507)` | `76,827,442,511,153,064` | `39,998,720,090,491,060,224` | `76,827,442,510,561,358` | `307,439,352,309,185,584` | `644,854,909,577,759,031,296` |

For comparison, split download alone has `W = 5·10^18` at `S = n/2`. Relative to it, `W` is lower by:
- 17.0% in the `S ≤ 1n` row;
- 20.4% in the `S ≤ 1.1n` row;
- 51.1% in the `S ≤ 2n` row;
- 98.5% in the `S ≤ 4n` row;

The `S ≤ 2n` and `S ≤ 4n` rows are below my earlier split + FD(11, 5) sums by:
- 32.9% (`ea5fef52`);
- 95.8% (`93baf36b`).

The instances and copy counts were chosen by a parameter search over FDH, the starter's FD, my earlier FDZ and
split points under each budget. The search is descriptive; no optimality is claimed.

**Copies of the FDH points (rules §5.1).** Each native `FDH(D)` point has `n0 < n`, so the board also forms
its `k = ⌈n/n0⌉` copies. The protected checker's `copies` conversion gives:

| Native point | `n0` | copies `k` | `S` | `S/n` | `W` | `C` | `L` | `P` |
|---|---|---|---|---|---|---|---|---|
| `FDH(11)` | `11,557,797,888` | 865,216,722 | `29,728,620,199,538,589,696` | 2.97 | `790,891,290,069,721,296` | `790,891,255,461,052,437` | `3,164,321,935,928,253,816` | `246,743,442,370,330,361,856` |
| `FDH(13)` | `170,403,430,400` | 58,684,265 | `32,262,015,867,494,072,320` | 3.23 | `472,099,692,512,977,840` | `472,099,689,696,133,145` | `1,888,905,221,127,293,249` | `321,668,221,280,382,484,480` |
| `FDH(15)` | `2,541,445,447,680` | 3,934,769 | `34,610,594,144,900,349,952` | 3.46 | `281,386,160,398,285,496` | `281,386,160,177,938,461` | `1,125,895,253,261,315,040` | `403,769,494,877,569,810,432` |
| `FDH(17)` | `38,233,804,308,480` | 261,549 | `36,809,749,341,847,683,072` | 3.68 | `167,535,309,087,206,208` | `167,535,309,070,467,105` | `670,380,177,039,151,468` | `492,575,262,340,921,491,456` |
| `FDH(19)` | `579,096,802,099,200` | 17,269 | `38,886,330,982,530,547,712` | 3.89 | `99,673,754,368,932,072` | `99,673,754,367,688,741` | `398,855,241,025,086,024` | `587,718,588,817,040,343,040` |
| `FDH(21)` | `8,818,817,014,824,960` | 1,134 | `40,856,655,819,505,139,712` | 4.09 | `59,262,212,132,921,952` | `59,262,212,132,831,273` | `237,154,874,082,399,920` | `688,835,119,638,071,476,224` |
| `FDH(23)` | `134,896,529,040,998,400` | 75 | `43,234,556,422,756,761,600` | 4.32 | `35,628,835,273,120,200` | `35,628,835,273,113,645` | `142,585,562,622,827,338` | `804,932,841,550,440,038,400` |
| `FDH(25)` | `2,071,111,375,876,128,768` | 5 | `46,116,860,184,273,879,040` | 4.61 | `21,663,732,555,121,120` | `21,663,732,555,120,689` | `86,701,570,296,333,139` | `940,149,442,806,604,759,040` |

Between `S ≈ 3.2n` and `4.6n` these trade storage against `W`. For example, `FDH(25)` copies reach
`W = 21,663,732,555,121,120` at `S = 4.61n`.
