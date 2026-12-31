# Two-server cube PIR with subset-XOR tables: W ≈ 3.21·10^18 at C = 12,936,082 and L = 32,350,207, n = 10^19

> Written against `rules.md` revision 6.4, sections 2 to 8. The protocol is the classical two-server cube scheme of
> Chor, Goldreich, Kushilevitz and Sudan (d = 3). Query, answer format and reconstruction are unchanged, so `C` and
> `L` are the same as for the plain cube (my submission `1e670e9f`). The servers, however, store **subset-XOR tables**
> instead of the raw cube. The two big partial-sum passes of the answer then read one precomputed plane per chunk of
> `g` coordinates, at an address formed directly by the chunk's `g` query bits, instead of `g` raw slices. This cuts
> server work from about `5·n0` to about `2·n0·(1/g1 + 1/g2)`, a factor of about 15.6 at the listed
> `(g1, g2) = (13, 12)`, in exchange for storage `S ≈ 971·n` (inside the `1000·n` cap) and preprocessing.
>
> Every quantity is exact for the circuits described. `costs.py` evaluates the theorem (section 0), builds every
> circuit gate by gate at small parameters, and checks the block layout (section 6). One native point is listed
> (`n0 = 2^42 · 2,273,737 ≥ 10^19`, served by padding, rules §5.1).

Notation. `w = 32768`. `[P]` is 1 if `P` holds and 0 otherwise. `ℓ(N) = ⌈log₂ N⌉ = (N−1).bit_length()`. Bits are
listed LSB first. `⊕` is XOR. For a vector `t` and an index `v`, `t_v` is its coordinate `v`. `e^{(k)}` is the
one-hot vector of `i_k`. For a set or bit pattern `P`, `P_k` is its bit `k`.

## 0. The theorem

**Theorem.** Let `a, b ≥ 2`, `m3 ≥ 3`, `g1, g2 ≥ 1` be integers with `w | 2^{a+b}` and `w | 2^a·m3`. Put
`m1 = 2^a`, `m2 = 2^b`, `n0 = m1·m2·m3`, `M = m1 + m2 + m3` and `c = ℓ(m3)`.

Cut `[0, m3)` into `K1 = ⌈m3/g1⌉` consecutive chunks. Chunk `u` is `[u·g1, u·g1 + s_u)`, with `s_u = g1` for
`u < K1 − 1` and `s_{K1−1} = m3 − (K1−1)·g1`. Cut `[0, m2)` the same way into `K2 = ⌈m2/g2⌉` chunks of sizes `r_d`.
Put `Σ_A = Σ_u 2^{s_u}`, `Σ_B = Σ_d 2^{r_d}`, `J1 = m1·m2/w` and `J2 = m1·m3/w`, which are integers by assumption.

There is a two-server PIR scheme `CUBE-T(a, b, m3, g1, g2)` for databases of `n0` bits, with perfect correctness
(`ε_c = 0`) and perfect privacy (`ε_p = 0`). Both servers are identical. For each server `j ∈ {1, 2}`:

| Quantity | Value |
|---|---|
| `S_j` | `m1·m2·Σ_A + m1·m3·Σ_B` |
| `R_j` | `K1·J1 + K2·J2` |
| `B_j` | `K1·J1 + K2·J2` |
| `U_j` | `w·(K1·J1 + K2·J2) = K1·m1·m2 + K2·m1·m3` |
| `G_A,j` | `(K1 + 3)·m1·m2 + (K2 + 1)·m1·m3 − M` |
| `G_P,j` | `m1·m2·Σ_u (2^{s_u} − s_u − 1) + m1·m3·Σ_d (2^{r_d} − r_d − 1)` |
| `C_q,j` | `M` |
| `C_a,j` | `M` |

For the client (identical to the plain cube):

    G_Q = dec(m1, a) + dec(m2, b) + dec(m3, c) + M,        G_R = 3·M − 1,

where `dec(G, k)` (defined for `k ≥ 1` and `2^(k−1) < G ≤ 2^k`) is the exact gate count of the one-hot decoder
`DEC(G, k)` of §4.4:

    dec(2, 1) = 0;   for k ≥ 2, with k1 = ⌊k/2⌋, k2 = k − k1, H = ⌈G / 2^k1⌉:
    dec(G, k) = ( G − [H = 2]·(2^(k1+1) − G) − [G − (H−1)·2^k1 = 1] ) + dec(H, k2) + dec(2^k1, k1).

The scored costs of the native point are therefore

    W = (2K1 + 3)·m1·m2 + (2K2 + 1)·m1·m3 − M,   S = S_j,   C = 2·M,   L = G_Q + G_R,   P = S_j + G_P,j.

**Listed point.** `(a, b, m3, g1, g2) = (21, 21, 2,273,737, 13, 12)`. Then:
- `m1 = m2 = 2,097,152` and `n0 = 10,000,001,080,018,075,648 ≥ 10^19`;
- `M = 6,468,041` and `c = 22`;
- `m1·m2 = 4,398,046,511,104` and `m1·m3 = 4,768,372,097,024`;
- `J1 = 134,217,728` and `J2 = 145,519,168`;
- `K1 = 174,903` (174,902 chunks of 13 and the last of 11) and `K2 = 174,763` (174,762 chunks of 12 and the last
  of 8);
- `Σ_A = 174,902·8192 + 2048 = 1,432,799,232` and `Σ_B = 174,762·4096 + 256 = 715,825,408`.

Per server:

    S = 6,301,517,663,410,090,672,128 + 3,413,321,901,848,020,385,792 = 9,714,839,565,258,111,057,920
    R = B = 174,903·134,217,728 + 174,763·145,519,168 = 48,906,449,637,568
    U = w·R = 1,602,566,541,723,828,224
    G_A = 769,244,723,071,156,224 + 833,339,781,164,302,336 − 6,468,041 = 1,602,584,504,228,990,519
    G_P = 6,290,748,430,801,140,973,568 + 3,402,488,565,755,210,104,832 = 9,693,236,996,556,351,078,400
    C_q = C_a = 6,468,041

    G_Q = 2·2,100,456 + 2,277,132 + 6,468,041 = 12,946,085,   G_R = 3·6,468,041 − 1 = 19,404,122.

At the grid size `n = 10^19` (padding, `n0 ≥ n`):

    W = 3,205,151,045,952,818,743      S = 9,714,839,565,258,111,057,920     C = 12,936,082
    L = 32,350,207                     P = 19,408,076,561,814,462,136,320

The storage limits of rules §4.3 hold: `⌈n/2⌉ ≤ S = 971.48·n ≤ 1000·n`.

## 1. The scheme

**Index.** The index `i ∈ [0, n0)` arrives on `ℓ(n0) = a + b + c` wires, because
`2^(a+b)·(m3 − 1) ≤ n0 − 1 < 2^(a+b)·m3`. Wires `0..a−1` hold `i1 = i mod m1`, wires `a..a+b−1` hold
`i2 = ⌊i/m1⌋ mod m2`, and wires `a+b..ℓ−1` hold `i3 = ⌊i/(m1 m2)⌋ < m3`. All of this is wiring. Cell
`(α, β, γ) ∈ [m1]×[m2]×[m3]` is `x[α, β, γ] = x_{α + m1·β + m1·m2·γ}`, so `x_i = x[i1, i2, i3]`.

**Tables.** For chunk `u` of dimension 3 and a pattern `P ∈ {0,1}^{s_u}`, plane `A[u][P]` is the `m1 × m2` bit array

    A[u][P][α, β] = ⊕_{k < s_u, P_k = 1} x[α, β, u·g1 + k]          (plane position p = α + m1·β).

For chunk `d` of dimension 2 and `Q ∈ {0,1}^{r_d}`, plane `B[d][Q]` is the `m1 × m3` bit array

    B[d][Q][α, γ] = ⊕_{k < r_d, Q_k = 1} x[α, d·g2 + k, γ]          (plane position p = α + m1·γ).

Patterns are read as unsigned integers, LSB = `P_0`. `A[u][0]` and `B[d][0]` are all-zero planes. A one-element
pattern gives raw data.

**Data structure and layout (both servers identical).** `DS_j` is a sequence of whole `w`-bit blocks. Region A comes
first. For `u = 0..K1−1` in order, then `j = 0..J1−1`, then `P = 0..2^{s_u}−1`, the next block holds plane positions
`[j·w, (j+1)·w)` of `A[u][P]`, in order. So with `baseA_u = J1·Σ_{u'<u} 2^{s_{u'}}`, the block

    baseA_u + j·2^{s_u} + P

holds positions `[j·w, (j+1)·w)` of `A[u][P]`. Region B follows in the same way: with
`baseB_d = J1·Σ_A + J2·Σ_{d'<d} 2^{r_{d'}}`, block `baseB_d + j·2^{r_d} + Q` holds positions `[j·w, (j+1)·w)` of
`B[d][Q]`. Every block is full, because `w | m1·m2` and `w | m1·m3`. So `S_j = w·(J1·Σ_A + J2·Σ_B) = m1·m2·Σ_A +
m1·m3·Σ_B`. There is one copy, so there are no alignment gaps.

**Preprocessing.** For each chunk, the planes are produced in increasing pattern order:
- pattern 0 is the constant 0;
- a one-element pattern `{k}` is the raw slice (wiring);
- any other pattern `P` is `plane(P ⊕ low(P)) ⊕ plane(low(P))`, one XOR per plane bit, where `low(P)` is the lowest
  set bit of `P`.

**Query.** This is exactly the plain cube. The client draws `z = (z^{(1)}, z^{(2)}, z^{(3)})` with
`z^{(k)} ∈ {0,1}^{m_k}` (`M` fair coins). It sends `q_1 = z` to server 1 and `q_2 = z ⊕ (e^{(1)} ‖ e^{(2)} ‖ e^{(3)})`
to server 2, and keeps `e = e^{(1)} ‖ e^{(2)} ‖ e^{(3)}` as its state. `C_q,j = M`.

**State interface.** The state is the `M` wires `e_s`. Each `e_s` is a positive wire: either the output of a
counted gate of `G_Q`, or an index wire itself (wiring). No state bit is a complemented wire. This is why the
theorem requires `a, b ≥ 2` and `m3 ≥ 3`: every side then has `k ≥ 2` decoder input bits. The only decoder output
that is a complemented literal is `e_0 = ¬b_0` of the 1-bit base case `DEC(2, 1)`, and for `k ≥ 2` that base case
is used only inside the decoder, where its negation is absorbed into a counted AND gate (§4.4). For `k ≥ 2`, the
outputs taken from a sub-decoder unchanged (cases F1/F2) are `B_{Lv}` with `Lv ≥ 1` or `A_{H−1}` with
`H − 1 ≥ 1`, which are positive. `build_query` asserts that every state bit is positive. The reconstruction
circuit is built and counted with `e` as ordinary input wires.

**Answer.** A server receives `q = (t^{(1)}, t^{(2)}, t^{(3)})`. For chunk `u` of dimension 3, let `P_u` be the
integer whose `s_u` bits (LSB first) are the query wires `t^{(3)}_{u·g1}, …, t^{(3)}_{u·g1+s_u−1}`. For chunk `d` of
dimension 2, let `Q_d` be the integer whose `r_d` bits are `t^{(2)}_{d·g2}, …, t^{(2)}_{d·g2+r_d−1}`.

**Read nodes.**
- For every `u < K1` and `j < J1` there is one read node, with offset `P_u` (the `s_u` query wires, a binary number
  LSB first, rules §3) and constant base `baseA_u + j·2^{s_u}`. It outputs positions `[j·w, (j+1)·w)` of
  `A[u][P_u]`.
- For every `d < K2` and `j < J2` there is one read node, with offset `Q_d` and base `baseB_d + j·2^{r_d}`. It
  outputs positions `[j·w, (j+1)·w)` of `B[d][Q_d]`.

The address arithmetic is the free addition of a constant base (rules §3). No gate is spent on addresses. Write
`Â_u[p]` for the read output at plane position `p` of `A[u][P_u]`, and `B̂_d[p]` likewise. The server computes:

    E[α, β] = ⊕_{u<K1} Â_u[α + m1 β]                                (α < m1, β < m2)
    D1[α]   = ⊕_{β<m2} E[α, β] ∧ t^{(2)}_β                          (α < m1)
    D2[β]   = ⊕_{α<m1} E[α, β] ∧ t^{(1)}_α                          (β < m2)
    F[α, γ] = ⊕_{d<K2} B̂_d[α + m1 γ]                                (α < m1, γ < m3)
    D3[γ]   = ⊕_{α<m1} F[α, γ] ∧ t^{(1)}_α                          (γ < m3)

It sends `a = D1 ‖ D2 ‖ D3` (`C_a,j = M` bits). Each `⊕` over a list is a left-to-right chain of XOR gates; a
one-term list is the term itself (no gate).

**Reconstruction.** This is exactly the plain cube. With `a_1` from server 1 and `a_2` from server 2, the client
outputs `out = ⊕_{s<M} ( e_s ∧ (a_{1,s} ⊕ a_{2,s}) )`.

## 2. Correctness

**Lemma 0 (the tables give the cube's partial sums).** For the query `(T_1, T_2, T_3)` (identified with
`(t^{(1)}, t^{(2)}, t^{(3)})`), `E[α, β] = ⊕_{γ∈T_3} x[α, β, γ]` and `F[α, γ] = ⊕_{β∈T_2} x[α, β, γ]`.

*Proof.* By the layout, read node `(u, j)` addresses block `baseA_u + j·2^{s_u} + P_u`. That block holds positions
`[j·w, (j+1)·w)` of `A[u][P_u]`, and `P_u < 2^{s_u}`, so the address stays inside chunk `u`'s range. So
`Â_u[p] = A[u][P_u][p]`, and by definition this is `⊕_{γ ∈ chunk u ∩ T_3} x[α, β, γ]`, because `P_u`'s bit `k` is
`[u·g1 + k ∈ T_3]`. The chunks partition `[0, m3)`, so XOR-ing over `u` gives `⊕_{γ∈T_3}`. The same argument applies
to `F`. ∎

Hence, as in the plain cube:
- `D1[α] = X({α}, T_2, T_3)`;
- `D2[β] = X(T_1, {β}, T_3)`;
- `D3[γ] = ⊕_{α∈T_1} ⊕_{β∈T_2} x[α, β, γ] = X(T_1, T_2, {γ})`.

Here `X(A_1, A_2, A_3) = ⊕_{α∈A_1, β∈A_2, γ∈A_3} x[α, β, γ]`. The rest of the correctness argument is the plain
cube's, reproduced here:

For sets `A_1 ⊆ [m1]`, `A_2 ⊆ [m2]`, `A_3 ⊆ [m3]` (identified with their indicator vectors), write
`X(A_1, A_2, A_3) = ⊕_{α∈A_1, β∈A_2, γ∈A_3} x[α, β, γ]`. Let `T_k` be the set with indicator `z^{(k)}`, and
`T'_k = T_k △ {i_k}`, the set with indicator `z^{(k)} ⊕ e^{(k)}`. Server 2 receives `(T'_1, T'_2, T'_3)`.

**Lemma 1.** `⊕_{(B_1, B_2, B_3) ∈ Π_k {T_k, T'_k}} X(B_1, B_2, B_3) = x[i1, i2, i3]`.
*Proof.* `X` is additive (over `⊕`) in each argument separately. `X(T_1, ·, ·) ⊕ X(T'_1, ·, ·) = X({i1}, ·, ·)`,
because `T_1 △ T'_1 = {i1}`. Apply this in the three coordinates. ∎

Lemma 2 is now: for the query `(T_1, T_2, T_3)`, `D1[α] = X({α}, T_2, T_3)`, `D2[β] = X(T_1, {β}, T_3)` and
`D3[γ] = X(T_1, T_2, {γ})`. This is shown above.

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

Neither server uses coins, and `DS_j` does not depend on the index. Server `j`'s view (rules §7) consists of:
- `DS_j`;
- its query: `z`, or `z ⊕ e`;
- the blocks it reads: their addresses are fixed functions of the query, and their contents are fixed functions of
  `DS_j` and the addresses;
- its answer, a function of the above.

Server 1's query `z` is uniform on `{0,1}^M` for every index. Server 2's query `z ⊕ e` is uniform on `{0,1}^M` for
every fixed `e`. So each server's view has the same distribution for every index. The statistical distance is 0:
`ε_p = 0`, declared `kp = "perfect"`.

## 4. Circuits and exact gate counts

A gate is any function of at most two bits and costs 1 (rules §3). All gates built below are two-input gates on two
distinct non-constant wires. A negated literal used as a gate input (only the literals `¬i_r` that `DEC` produces for
its 1-bit base case) is absorbed into the truth table of the consuming gate, so **no NOT gate is built**. Every
circuit output is a positive wire. The builder merges identical gates; no two gates below have the same inputs, so
nothing merges.

### 4.1 Preprocessing and storage: `G_P,j`, `S_j`

For a chunk of size `s`, the `2^s` planes are made as follows:
- pattern 0: the constant 0, no gate;
- the `s` one-element patterns: wiring, no gate;
- each of the other `2^s − s − 1` patterns: one XOR per plane bit, whose inputs are a previously made plane bit
  (pattern `P ⊕ low(P)`, which has at least one set bit) and a raw data bit.

The two inputs are distinct non-constant wires. Different `(pattern, position)` pairs have different input pairs,
so nothing merges. Summing over chunks gives `G_P,j` of section 0, and `S_j` is the layout total of §1.

### 4.2 Answer: `G_A,j = (K1 + 3)·m1·m2 + (K2 + 1)·m1·m3 − M`

By line of §1:
- `E`: `m1·m2` chains of `K1` read wires, `(K1 − 1)·m1·m2` XORs.
- `D1`: `m1` chains of `m2` ANDs and `m2 − 1` XORs, `m1·(2 m2 − 1)`. `D2`: `m2·(2 m1 − 1)`.
- `F`: `(K2 − 1)·m1·m3` XORs.
- `D3`: `m3` chains of `m1` ANDs and `m1 − 1` XORs, `m3·(2 m1 − 1)`.

Sum: `(K1 − 1)m1m2 + 4m1m2 − m1 − m2 + (K2 − 1)m1m3 + 2m1m3 − m3 = (K1 + 3)m1m2 + (K2 + 1)m1m3 − M`.

The inputs of these gates are as follows:
- XORs of `E` and `F` combine read wires of different read nodes, or a chain prefix and a read wire.
- ANDs of `D1`/`D2` take an `E` wire and a query bit from different query blocks (`t^{(2)}` vs `t^{(1)}`).
- ANDs of `D3` take an `F` wire and a `t^{(1)}` bit.

So no two gates coincide. Every gate feeds an answer output:
- every `E[α, β]` feeds `D1[α]` and `D2[β]`;
- every `F[α, γ]` feeds `D3[γ]`;
- the chains end in outputs.

### 4.3 Reads: `R_j = B_j = K1·J1 + K2·J2`, `U_j = w·R_j`

There are `K1·J1 + K2·J2` read nodes, which is `R_j`. Read node `(u, j)` of region A addresses a block in
`[baseA_u + j·2^{s_u}, baseA_u + (j+1)·2^{s_u})`. These intervals are pairwise disjoint over all `(u, j)`, and they
are also disjoint from the intervals of region B. So the read nodes address pairwise distinct blocks on every
execution, and `B_j = R_j`. All addresses lie in `[0, S_j/w)`.

Every output wire of every read node feeds a gate on every execution:
- if `K1 ≥ 2`, every wire feeds an XOR of `E`, and likewise for `F` when `K2 ≥ 2`;
- if `K1 = 1` (or `K2 = 1`), every wire feeds the ANDs of `D1`/`D2` (or `D3`).

So `U_j = w·R_j` exactly, the number of distinct positions read. At the listed point,
`U_j = 1,602,566,541,723,828,224 ≤ S_j`. `W_j = w·R_j + G_A,j` and `C_j = 2M`.

### 4.4 Query: `G_Q = dec(m1, a) + dec(m2, b) + dec(m3, c) + M`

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

### 4.5 Reconstruction: `G_R = 3·M − 1`

There are `M` XORs `a_{1,s} ⊕ a_{2,s}`, `M` ANDs with `e_s` (absorbing negation when `e_s = ¬i_r`), and a chain of
`M − 1` XORs. These are all distinct gates, and all of them feed the output.

## 5. No padding (rules §5)

1. **Stored bits.** Every stored position is read on some execution. The block of `A[u][P]` at index `j` is read by
   read node `(u, j)` whenever the chunk's query bits equal `P`, which happens for suitable coins. Its wires then
   feed a gate (§4.3).
   - This includes the all-zero planes `A[u][0]` and `B[d][0]`: they are read when the chunk's query bits are all
     zero, and their wires feed the `E`/`F` (or `D`) gates exactly like any other plane. They are the value of the
     subset sum over the empty pattern, not unused storage.
   - There are no headers or gaps; every block is full.
2. **Message bits.** Each query bit of `q_j` is used:
   - `t^{(3)}` bits are read offsets;
   - `t^{(2)}` bits are read offsets for table B and also AND inputs of `D1`;
   - `t^{(1)}` bits feed `D2` and `D3`.

   Each changes the answer for suitable databases. No two query bits are equal on every execution, exactly as in the
   plain cube. Answer bit `D_k[v]` is used by the client whenever `i_k = v`, and it changes the output for suitable
   databases. Two answer bits are different functions of `(x, q)`.
3. **Removable gates/reads.** Section 4 shows there are no dead gates and no NOT gates, and every read feeds gates.
   `small_case_test()` runs an exact single-gate output-level scan (replacements `{0, 1, a, ¬a, b, ¬b}`) on the
   *joint* circuit: preprocessing, query, both answers (with their read nodes) and reconstruction, with all of
   `q_2`, both answers and the output as outputs. The scan covers every index and every coin vector, with the
   zero, all-ones, unit-vector and 8 random databases. For the instances `(a, b, m3, g1, g2) = (2,2,3,2,1)` and
   `(2,2,3,1,2)` it finds no removable gate. (These are kept small so that the whole test fits the 120 s sandbox
   run.) A sampled scan can only report false positives.

   The read nodes are simulated with their exact semantics (output = the addressed plane bit). In the scan,
   preprocessing gates are tested too: a change to a stored bit propagates through every read node that can address
   it.

   I also ran the challenge's shipped `checkers/odc_scan.py` (`scan_circuit_odc`) locally on six instances:
   `(2,2,3,1,1)`, `(2,2,3,2,1)`, `(2,2,3,1,2)`, `(2,2,3,3,3)`, `(2,2,3,2,4)` and `(2,2,4,3,3)`. These
   include last chunks shorter than `g`, chunks of size 1 and single-chunk tables (`g ≥ m`). The setup was:
   - each read node was expanded into an explicit multiplexer of gates, passed as `exempt_nodes`, because a read is a
     rule primitive and not a counted gate;
   - coins `z` were coin wires, and index and data wires were scanned inputs.

   It reports `0` const-, `0` input-wire- and `0` NOT-removable gates on all six, over every index, every coin
   vector, and the zero, all-ones, unit-vector and 4 random databases. A planted removable gate is detected by the
   built-in scan, as a sanity check.
4. **Static duplicate reads.** The read nodes address pairwise disjoint block ranges (§4.3), so no two coincide on
   any execution.
5. **Error-only subcircuits.** None. Both errors are exactly zero.

## 6. Cost script and small-case test (rules §8.5)

`costs.py` (standard library, exact integers) contains:
- `dec_count`, `chunks`, `counts(a, b, m3, g1, g2)` (the closed forms of section 0), `point()` (the listed point,
  including `R`, `B` and `U`) and `native_points()`;
- `build_dec`, `build_query`, `build_prep`, `build_answer` and `build_recon`: the gate-level construction of §1 and
  §4, with the same code for every parameter. The builder absorbs input negations into gate tables, merges
  identical gates, and asserts that no gate is degenerate or has a constant input. `RCirc` adds read nodes, with
  the exact semantics "output = plane bit at the offset's value";
- `layout`, `layout_test` and `listed_layout_check`: the block layout of §1.

`small_case_test()` (about 50 s) does five things.
1. **Exact counts and full protocol simulation.** For 6 instances `(a, b, m3, g1, g2)`:

       (2,2,3,1,1) (2,2,3,2,1) (2,2,3,1,2) (2,2,3,3,4) (2,2,4,3,3) (2,2,5,2,1)

   it builds the preprocessing, query, answer and reconstruction circuits separately. It asserts that their gate
   counts and the number of stored bits equal `counts()`, that every gate feeds an output, and that `t^{(3)}` enters
   the answer only as read offsets. It then simulates the whole protocol (preprocessing, query, read nodes, both
   answers, reconstruction) on **every** index `i < n0` and **every** coin vector `z ∈ {0,1}^M`, on the zero
   database, every unit vector and 8 random databases. It checks `q_2 = z ⊕ e`, that every state bit `e_s` is a
   positive wire, and that `out = x_i`.
2. **Larger instances.** Closed-form counts on 6 larger built instances (up to `n0 = 592`, chunk sizes up to 11).
3. **Layout at scaled block sizes.** For 7 instances at block sizes `β ∈ {2, 4, 8}` dividing `m1 m2` and `m1 m3`, it
   materialises `DS_j` from a random database through the layout of §1. For every read node and every offset value
   it checks that the addressed block holds exactly the right plane positions, that no two (node, offset) pairs
   address the same block, that every block is addressed, and that `β·(#blocks) = S_j`. The gate-level circuits do
   not depend on the block size; only `R`, `B` and `U` do.
4. **Layout at the listed point.** For `β = w`, it checks that the chunk ranges are consecutive and end exactly at
   `S_j/w`, and that `R_j` matches `point()`.
5. **ODC scans.** It runs the scans of §5 item 3.

For a fixed index and coin vector, the answers and the output are `GF(2)`-linear in `x` (preprocessing is XOR-only;
reads select fixed plane bits). So the zero database plus all unit vectors determine the output on every database,
and the protocol test is exhaustive over databases as well.

**Branch coverage.**
- The listed point's decoders are those of the plain cube: `DEC(2^21, 21)` and `DEC(2,273,737, 22)`, with the
  branches `k = 1` (43 times), generic AND (41), F1 (once) and F2 (twice). The decoders of the 6 protocol
  instances exercise `k = 1` 37 times, generic AND 61 times, F1 5 times and F2 6 times.
- The table structure at the listed point has full chunks, a shorter last chunk in both tables (11 of 13, 8 of 12),
  and `K1, K2 ≥ 2`. The small cases cover full and shorter last chunks, single-element chunks, and `K = 1` as well as
  `K ≥ 2`.

The stdin entry point accepts `{"mode": "small_case_test"}`, which runs the test, and `{"mode": "size", "k": 19}`,
which prints the native point in the checker's format, the pad conversion and the scores.

## 7. Relation to published work

- **The protocol.** It is the two-server cube scheme of Chor, Goldreich, Kushilevitz and Sudan, *Private
  Information Retrieval* (FOCS 1995 / JACM 1998), with the circuits of my plain-cube submission `1e670e9f`. The
  query, decoder and reconstruction are unchanged, and the answer format is unchanged.
- **Subset-sum tables.** Precomputing XORs over all subsets of small chunks so that a selection-weighted sum costs
  one lookup per chunk is the classical "four Russians" table method (Arlazarov, Dinic, Kronrod and Faradzev, 1970).
  Server-side preprocessing of this kind for PIR goes back to Beimel, Ishai and Malkin, *Reducing the servers'
  computation in private information retrieval: PIR with preprocessing* (CRYPTO 2000 / J. Cryptology 2004), who
  apply it to the CGKS-type schemes.

What is new here:
- the specific instantiation with two tables (dimension-3 chunks for `E`, dimension-2 chunks for `F`);
- the use of the chunk's query bits directly as the read offset, with no address gates;
- the block layout that makes every read a full, aligned block;
- the exact circuits and counts;
- the listed point.

No new mathematical claim is made beyond the exact accounting.
