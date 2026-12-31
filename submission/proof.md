# Two-server cube PIR (d = 3) with power-of-two sides: C ≈ 1.29·10^7, L ≈ 3.2·10^7 at n = 10^19

> Written against `rules.md` revision 6.4, sections 2 to 8. This is the classical two-server scheme of Chor,
> Goldreich, Kushilevitz and Sudan for a 3-dimensional cube, where each server simulates the four cube corners within
> Hamming distance 1 of its own corner, made exact as Boolean circuits. Two sides are powers of two, so all index
> arithmetic is wiring. Every quantity is exact for the circuits described. `costs.py` evaluates the theorem
> (section 0) and builds every circuit gate by gate at small parameters (section 6). One native point is listed
> (`n0 = 2^42 · 2,273,737 ≥ 10^19`, served by padding, rules §5.1).

Notation. `w = 32768`. `[P]` is 1 if `P` holds and 0 otherwise. `ℓ(N) = ⌈log₂ N⌉ = (N−1).bit_length()`. Bits are
listed LSB first. `⊕` is XOR. For a vector `t` and an index `v`, `t_v` is its coordinate `v`. `e^{(k)}` is the
one-hot vector of `i_k`.

## 0. The theorem

**Theorem.** Let `a ≥ 1`, `b ≥ 1`, `m3 ≥ 2` be integers. Put `m1 = 2^a`, `m2 = 2^b`, `n0 = m1·m2·m3`,
`M = m1 + m2 + m3` and `c = ℓ(m3)`. There is a two-server PIR scheme `CUBE(a, b, m3)` for databases of `n0` bits,
with perfect correctness (`ε_c = 0`) and perfect privacy (`ε_p = 0`). Both servers are identical. For each server
`j ∈ {1, 2}`:

| Quantity | Value |
|---|---|
| `S_j` | `n0` |
| `R_j` | `⌈n0 / w⌉` |
| `B_j` | `⌈n0 / w⌉` |
| `U_j` | `n0` |
| `G_A,j` | `4·n0 + 4·m1·m2 − M` |
| `G_P,j` | `0` |
| `C_q,j` | `M` |
| `C_a,j` | `M` |

For the client:

    G_Q = dec(m1, a) + dec(m2, b) + dec(m3, c) + M,        G_R = 3·M − 1,

where `dec(G, k)` (defined for `k ≥ 1` and `2^(k−1) < G ≤ 2^k`) is the exact gate count of the one-hot decoder
`DEC(G, k)` of §4.3:

    dec(2, 1) = 0;   for k ≥ 2, with k1 = ⌊k/2⌋, k2 = k − k1, H = ⌈G / 2^k1⌉:
    dec(G, k) = ( G − [H = 2]·(2^(k1+1) − G) − [G − (H−1)·2^k1 = 1] ) + dec(H, k2) + dec(2^k1, k1).

(`2^(c−1) < m3 ≤ 2^c` holds by the definition of `c`, and `m1 = 2^a` satisfies `2^(a−1) < m1 ≤ 2^a`, so every
`dec` above is defined.) The scored costs of the native point are therefore

    W = w·⌈n0/w⌉ + 4·n0 + 4·m1·m2 − M,   S = n0,   C = 2·M,   L = G_Q + G_R,   P = n0.

**Listed point.** `a = b = 21`, `m3 = 2,273,737 = ⌈10^19 / 2^42⌉`. Then `m1 = m2 = 2,097,152`,
`n0 = 10,000,001,080,018,075,648 ≥ 10^19`, `M = 6,468,041`, `c = 22`, `ℓ(n0) = 64`, `n0 / w = 305,175,814,209,536`
(exact), `4·m1·m2 = 17,592,186,044,416`, `dec(2^21, 21) = 2,100,456`, `dec(2,273,737, 22) = 2,277,132`. Per server:

    S = U = 10,000,001,080,018,075,648,   R = B = 305,175,814,209,536,   G_A = 40,000,021,912,251,878,967,
    G_P = 0,   C_q = C_a = 6,468,041,

    G_Q = 2·2,100,456 + 2,277,132 + 6,468,041 = 12,946,085,   G_R = 3·6,468,041 − 1 = 19,404,122.

At the grid size `n = 10^19` (padding, `n0 ≥ n`):

    W = 50,000,022,992,269,954,615     S = 10,000,001,080,018,075,648     C = 12,936,082
    L = 32,350,207                     P = 10,000,001,080,018,075,648

`⌈n/2⌉ ≤ S ≤ 1000·n` holds.

## 1. The scheme

**Index.** The index `i ∈ [0, n0)` arrives on `ℓ(n0) = a + b + c` wires. (Indeed
`2^(a+b)·(m3 − 1) ≤ n0 − 1 < 2^(a+b)·m3`, so `(n0−1).bit_length() = a + b + (m3−1).bit_length()`.) Wires `0..a−1` hold
`i1 = i mod m1`, wires `a..a+b−1` hold `i2 = ⌊i/m1⌋ mod m2`, and wires `a+b..ℓ−1` hold `i3 = ⌊i/(m1 m2)⌋`, with
`i3 < m3` because `i < n0`. All of this is wiring. Cell `(α, β, γ) ∈ [m1]×[m2]×[m3]` is
`x[α, β, γ] = x_{α + m1·β + m1·m2·γ}`, so `x_i = x[i1, i2, i3]`.

**Data structures (both servers identical).** `DS_j = x`: position `p` holds `x_p`, so `S_j = n0`. Preprocessing
is the identity, which is wiring with no gates. One copy, so there are no alignment gaps.

**Query.** The client draws `z = (z^{(1)}, z^{(2)}, z^{(3)})` with `z^{(k)} ∈ {0,1}^{m_k}` (`M` fair coins). It
sends `q_1 = z` to server 1 and `q_2 = z ⊕ (e^{(1)} ‖ e^{(2)} ‖ e^{(3)})` to server 2, where `e^{(k)} ∈ {0,1}^{m_k}`
is the one-hot vector of `i_k` (`e^{(k)}_v = [i_k = v]`). It keeps the `M` wires `e = e^{(1)} ‖ e^{(2)} ‖ e^{(3)}`
as its state. `C_q,j = M`.

**Answer.** A server receives `q = (t^{(1)}, t^{(2)}, t^{(3)})` and computes

    E[α, β] = ⊕_{γ<m3} x[α, β, γ] ∧ t^{(3)}_γ                    (α < m1, β < m2)
    D1[α]   = ⊕_{β<m2} E[α, β] ∧ t^{(2)}_β                        (α < m1)
    D2[β]   = ⊕_{α<m1} E[α, β] ∧ t^{(1)}_α                        (β < m2)
    u[α, β] = t^{(1)}_α ∧ t^{(2)}_β
    D3[γ]   = ⊕_{α<m1, β<m2} x[α, β, γ] ∧ u[α, β]                (γ < m3)

and sends `a = D1 ‖ D2 ‖ D3` (`C_a,j = M` bits). Each `⊕` over a list is a left-to-right chain of XOR gates, and the
lists are in the order written (for `D3`, `α` runs fastest). The stored bits reach the circuit through `⌈n0/w⌉` read
nodes at the constant addresses `0, …, ⌈n0/w⌉ − 1` (empty offset, constant base). Read node `r` supplies the wires of
positions `[r·w, (r+1)·w)`.

**Reconstruction.** With `a_1` from server 1 and `a_2` from server 2 (each indexed `0..M−1` like `e`), the client
outputs

    out = ⊕_{s<M} ( e_s ∧ (a_{1,s} ⊕ a_{2,s}) ).

## 2. Correctness

For sets `A_1 ⊆ [m1]`, `A_2 ⊆ [m2]`, `A_3 ⊆ [m3]` (identified with their indicator vectors), write
`X(A_1, A_2, A_3) = ⊕_{α∈A_1, β∈A_2, γ∈A_3} x[α, β, γ]`. Let `T_k` be the set with indicator `z^{(k)}`, and
`T'_k = T_k △ {i_k}`, the set with indicator `z^{(k)} ⊕ e^{(k)}`. Server 2 receives `(T'_1, T'_2, T'_3)`.

**Lemma 1.** `⊕_{(B_1, B_2, B_3) ∈ Π_k {T_k, T'_k}} X(B_1, B_2, B_3) = x[i1, i2, i3]`.
*Proof.* `X` is additive (over `⊕`) in each argument separately. `X(T_1, ·, ·) ⊕ X(T'_1, ·, ·) = X({i1}, ·, ·)`,
because `T_1 △ T'_1 = {i1}`. Apply this in the three coordinates. ∎

**Lemma 2 (what a server's answer gives).** For the query `(T_1, T_2, T_3)`, `D1[α] = X({α}, T_2, T_3)`,
`D2[β] = X(T_1, {β}, T_3)` and `D3[γ] = X(T_1, T_2, {γ})`.
*Proof.* Expand the definitions: `E[α, β] = X({α}, {β}, T_3)`, and `u[α, β] = [α ∈ T_1 ∧ β ∈ T_2]`. ∎

Split the eight corners of Lemma 1 by the number of primes. Corners with at most one prime are
`X(T_1, T_2, T_3)` and `X(T_1 △ {i1}, T_2, T_3) = X(T_1, T_2, T_3) ⊕ X({i1}, T_2, T_3)`, plus the two analogous
corners. Their XOR is `X({i1}, T_2, T_3) ⊕ X(T_1, {i2}, T_3) ⊕ X(T_1, T_2, {i3})`, because the term `X(T_1, T_2, T_3)`
appears four times. By Lemma 2 this is `D1[i1] ⊕ D2[i2] ⊕ D3[i3]` of server 1's answer. The corners with at least
two primes are, symmetrically, those with at most one non-prime. They are the corners at distance at most 1 from
`(T'_1, T'_2, T'_3)`, because `T_k = T'_k △ {i_k}`. Their XOR is `D1[i1] ⊕ D2[i2] ⊕ D3[i3]` of server 2's answer.
Hence

    x_i = ⊕_{k=1..3} ( D_k^{(1)}[i_k] ⊕ D_k^{(2)}[i_k] ).

The client's output equals this: `e` has exactly three ones, at positions `i1`, `m1 + i2` and `m1 + m2 + i3`, and
the corresponding answer positions are `D1[i1]`, `D2[i2]` and `D3[i3]`. The output is right for every database,
index and coin string: `ε_c = 0`, declared `kc = "perfect"`.

## 3. Privacy

Neither server uses coins, and `DS_j` does not depend on the index. Server 1 receives `z`, which is uniform on
`{0,1}^M` for every index. Server 2 receives `z ⊕ e`, and for every fixed `e` this is uniform on `{0,1}^M`. So each
server's query distribution, and therefore its whole view (rules §7), is the same for every index. The statistical
distance is 0 for each server: `ε_p = 0`, declared `kp = "perfect"`.

## 4. Circuits and exact gate counts

A gate is any function of at most two bits and costs 1 (rules §3). All gates built below are two-input gates on two
distinct non-constant wires. A negated literal used as a gate input (only the literals `¬i_r` that `DEC` produces for
its 1-bit base case) is absorbed into the truth table of the consuming gate, so **no NOT gate is built**. Every
circuit output is a positive wire. The builder merges identical gates; no two gates below have the same inputs, so
nothing merges.

### 4.1 Preprocessing and storage

`DS_j = x` is wiring: `G_P,j = 0`, `S_j = n0`, `P = n0`.

### 4.2 Answer: `G_A,j = 4·n0 + 4·m1·m2 − M`, `R_j = B_j = ⌈n0/w⌉`, `U_j = n0`

The gates by line of §1:
- `E`: `m1·m2` chains, each of `m3` ANDs and `m3 − 1` XORs: `m1·m2·(2·m3 − 1) = 2·n0 − m1·m2`.
- `D1`: `m1·(2·m2 − 1)`. `D2`: `m2·(2·m1 − 1)`. Together `4·m1·m2 − m1 − m2`.
- `u`: `m1·m2` ANDs.
- `D3`: `m3` chains of `m1·m2` ANDs and `m1·m2 − 1` XORs: `2·n0 − m3`.

Sum: `(2n0 − m1m2) + (4m1m2 − m1 − m2) + m1m2 + (2n0 − m3) = 4·n0 + 4·m1·m2 − M`.

The AND gates of `E` take `(x-cell, t^{(3)}_γ)`. Those of `D3` take `(x-cell, u-gate)`. Those of `D1` and `D2` take
`(E-gate, query bit)` with different query blocks. Those of `u` take two query bits from different blocks. So no two
gates coincide. Every gate feeds an answer output: every `E[α, β]` feeds `D1[α]` and `D2[β]`, every `u` gate feeds
`D3`, and the chains end in outputs.

The `⌈n0/w⌉` read addresses are distinct constants, so `B_j = R_j`. Every stored position feeds a gate (an AND of
`E` and of `D3`), so `U_j = n0`. For the listed point `w | n0`, so the last block is full.
`W_j = w·⌈n0/w⌉ + G_A,j` and `C_j = 2M`.

### 4.3 Query: `G_Q = dec(m1, a) + dec(m2, b) + dec(m3, c) + M`

`e^{(1)} = DEC(m1, a)` on wires `i_0..i_{a−1}`, `e^{(2)} = DEC(m2, b)` on wires `i_a..i_{a+b−1}`, and
`e^{(3)} = DEC(m3, c)` on wires `i_{a+b}..i_{ℓ−1}`. Then `q_{2,s} = z_s ⊕ e_s` for each `s < M`: one gate each. The
gate is an XNOR when `e_s` is a negated literal. `q_1 = z` is wiring.

**Decoder `DEC(G, k)`.** It works on `k` wires `b_0..b_{k−1}` carrying `v ∈ [0, G)`, `2^(k−1) < G ≤ 2^k`:

    DEC(G, k):
      if k = 1:  return e_0 = ¬b_0, e_1 = b_0                              (literals; G = 2)
      k1 = ⌊k/2⌋, k2 = k − k1, H = ⌈G / 2^k1⌉
      A = DEC(H, k2) on b_{k1}..b_{k−1};  B = DEC(2^k1, k1) on b_0..b_{k1−1}
      for v = Hv·2^k1 + Lv in [0, G):
          if H = 2 and Lv ≥ G − 2^k1:              e_v = B_{Lv}            (F1)
          elif Hv = H − 1 and G − (H−1)·2^k1 = 1:   e_v = A_{Hv}            (F2)
          else:                                    e_v = A_{Hv} ∧ B_{Lv}   (one gate)

*Range.* For `k ≥ 2`: `2^(k2−1) < H ≤ 2^k2`. The bound `H ≤ 2^k2` follows from `G ≤ 2^k`. The bound `H > 2^(k2−1)`
follows from `G > 2^(k−1)` and the integrality of `2^(k2−1)`. So the recursion is well defined. The high part of
`v < G` lies in `[0, H)`. Since `H ≥ 2`, `G > 2^k1`, so every low value occurs with high part 0.

*Correctness (`e_u = [v = u]` for all `u < G`, every `v < G`).* Use induction on `k`. The generic case is the AND of
two correct one-hot bits. In case F1, `H = 2` and `Lu ≥ G − 2^k1`: low value `Lu` occurs only with high part 0 among
`v < G`, so `B_{Lu} = [v = u]`. In case F2, the last high value `H − 1` occurs with exactly one `v < G`, namely
`(H−1)·2^k1`, so `A_{H−1} = [v = u]`.

*Count.* There is one AND per `v` outside F1 and F2. F1 covers `2^(k1+1) − G` values when `H = 2` (all with
`Hv = 0`). F2 covers one value when `G − (H−1)·2^k1 = 1` (with `Hv = H − 1 ≥ 1`). The two cases are disjoint. Adding
the recursive parts gives `dec(G, k)` of section 0. `A` and `B` act on disjoint wires, and the AND gates have
distinct input pairs, so nothing merges. Every output of `A` and `B` is used by the loop:
- `B_L` is used by `v = L`.
- `A_{H'}` is used by `v = H'·2^k1`, either through a gate or through F2. That `v` is never in F1, because F1 has
  `Hv = 0`, and for `H' = 0` we have `Lv = 0 < G − 2^k1`.

So no decoder gate is dead, and every `e_s` is used by `q_{2,s}`.

For a full range (`G = 2^k`) neither F1 nor F2 occurs. So `dec(2^21, 21) = 2,100,456` is the plain recursive decoder.

### 4.4 Reconstruction: `G_R = 3·M − 1`

There are `M` XORs `a_{1,s} ⊕ a_{2,s}`, `M` ANDs with `e_s` (absorbing negation when `e_s = ¬i_r`), and a chain of
`M − 1` XORs. These are all distinct gates, and all of them feed the output.

## 5. No padding (rules §5)

1. **Stored bits.** Every stored position feeds an AND gate of the answer on every execution (`U_j = S_j`). There
   are no headers or gaps.
2. **Message bits.** Query bit `s` of `q_j` feeds the answer circuit: `t^{(3)}_γ` feeds `E`, `t^{(1)}_α` and
   `t^{(2)}_β` feed `D1`/`D2`/`u`. It changes the answer for suitable databases, so it is not ignored. No two query
   bits are equal on every execution: the bits of `q_1` are independent coins, and for `q_2`, `z_s ⊕ e_s` and
   `z_{s'} ⊕ e_{s'}` differ when `z_s ≠ z_{s'}` and neither position is hot. Answer bit `D_k[v]` is used by the client
   whenever `i_k = v`, and it changes the output for suitable databases. Two answer bits are different functions of
   `(x, q)`.
3. **Removable gates/reads.** Section 4 shows there are no dead gates and no NOT gates. Every read feeds gates.
   `small_case_test()` runs an exact single-gate output-level scan (replacements `{0, 1, a, ¬a, b, ¬b}`) on the
   *joint* circuit: query, both answers and reconstruction, with all of `q_2`, both answers and the output as
   outputs. The scan covers every index and every coin vector:
   - `(a, b, m3) = (1, 1, 2)`: over all `2^8` databases;
   - `(1, 1, 3)`, `(2, 1, 3)`, `(1, 2, 3)`, `(1, 1, 5)`, `(2, 2, 2)`, `(1, 1, 7)`: over the zero database, the all-ones
     database, every unit vector and 16 random databases. A sampled scan can only report false positives.

   It finds no removable gate. The challenge's shipped `checkers/odc_scan.py` (`scan_circuit_odc`, coins `z` as coin
   wires, index and data wires as scanned inputs) reports `0` const-, `0` input-wire- and `0` NOT-removable gates on
   the same seven instances (run locally; it is not part of the sandbox runs).
4. **Static duplicate reads.** The read addresses are distinct constants.
5. **Error-only subcircuits.** None. Both errors are exactly zero.

## 6. Cost script and small-case test (rules §8.5)

`costs.py` (standard library, exact integers) contains the following.
- `dec_count`, `counts(a, b, m3)` (the closed forms of section 0), `point()` (the listed point) and
  `native_points()`.
- `build_dec`, `build_query`, `build_answer`, `build_recon`. This is the gate-level construction of §4, with the same
  code for every parameter. The builder absorbs input negations into gate tables, merges identical gates, and
  asserts that no gate is degenerate or has a constant input.
- `small_case_test()` (about 18 s), which does three things.
  1. For the 10 instances `(a, b, m3) ∈ {(1,1,2), (1,1,3), (1,2,3), (2,1,2), (2,1,3), (1,1,5), (2,2,3), (1,2,5),
     (2,1,6), (1,1,7)}`, it builds the three circuits separately and asserts that their gate counts equal `counts()`
     and that every gate feeds an output. It then simulates the whole protocol on **every** index `i < n0` and
     **every** coin vector `z ∈ {0,1}^M`, on the zero database, every unit vector and 24 random databases. It checks
     that `q_2 = z ⊕ e` with `e` the one-hot of `(i1, i2, i3)` and that the output equals `x_i`.
  2. It checks the closed-form counts on four larger built instances, up to `n0 = 592`.
  3. It runs the ODC scans of §5 item 3.

  For a fixed index and coin vector, the answers and the output are `GF(2)`-linear in `x`. The output is an XOR of
  ANDs whose other input depends only on `(i, z)`. So the zero database plus all unit vectors determine the output
  on every database, and the protocol test is exhaustive over databases as well.

**Branch coverage.** The listed point's decoders are `DEC(2^21, 21)` and `DEC(2,273,737, 22)`. Together they use
the branches `k = 1` (43 times), generic AND (41), F1 (once) and F2 (twice). The small cases exercise `k = 1` 49
times, generic AND 19 times, F1 7 times and F2 10 times. The answer and reconstruction circuits have no branches
beyond the loops shown.

The stdin entry point accepts `{"mode": "small_case_test"}`, which runs the test, and `{"mode": "size", "k": 19}`,
which prints the native point in the checker's format, the pad conversion and the scores.

## 7. Relation to published work

The protocol is the two-server cube scheme of Chor, Goldreich, Kushilevitz and Sudan, *Private Information
Retrieval* (FOCS 1995 / JACM 1998). In that scheme the database is a 3-dimensional cube; the `2^3` corners
`(T_k or T_k △ {i_k})` are covered by the radius-1 Hamming balls around `000` and `111`; and each server sends, per
dimension, the vector of partial XORs from which the client takes one bit. This gives `O(n^{1/3})` communication. The
fact that the four copies of `X(T_1, T_2, T_3)` cancel, so that a server sends exactly `m1 + m2 + m3` bits, is part of
that standard analysis. What is new here:
- the choice of power-of-two sides `m1 = m2 = 2^21`, which makes index decoding pure wiring;
- the explicit circuits: an answer circuit of `4·n0 + 4·m1·m2 − M` gates that shares the partial sums `E` between
  `D1` and `D2`, and a range-aware decoder for the side `m3 = 2,273,737`;
- their exact counts;
- the listed point.

No new mathematical claim is made.
