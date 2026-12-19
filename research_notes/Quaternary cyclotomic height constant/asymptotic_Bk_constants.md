# Asymptotic height constants B_k (and ε_k, C_k, c_k) for cyclotomic polynomials of fixed order k, especially k = 4

Notation used throughout: n = p_1 p_2 … p_k, odd primes p_1 < … < p_k; A_n = A(n) = height of Φ_n;
M_n = ∏_{i=1}^{k-2} p_i^{2^{k-1-i}-1} (M = 1 for k ≤ 2, p for k = 3, p³q for k = 4, p⁷q³r for k = 5, p¹⁵q⁷r³s for k = 6).
All primary sources were read in full text from arXiv (PDF → pdftotext). "Derived" marks arithmetic done by me from a quoted formula.

## 1. Bzdęga 2012 ("On the height of cyclotomic polynomials", Acta Arith. 152, arXiv:1012.3897): the sup-constants ε_k and the recursion

### Takeaway
The 2012 paper's constant ε_k is *exactly* the user's sup-constant (ε_4 = C₄ := sup A(pqrs)/(p³q) over all tuples); the paper proves ε_4 ≤ ε_3 by a one-line argument, so the published quaternary bound is 3/4 (with Bachman's ε_3 ≤ 3/4) and 2/3 once ε_3 = 2/3 is known. The general recursion (Lemma 3) is useless at k = 4 (it gives 1) and only bites for k ≥ 5.

### Cited Findings
- Definition (p. 2): "By ε_k we denote the smallest positive real number for which the inequality A_{p_1…p_k} ≤ ε_k M_k holds with any distinct primes p_1,…,p_k." So ε_k is a sup over *all* tuples, not an asymptotic constant. — [arXiv:1012.3897](https://arxiv.org/abs/1012.3897)
- Known bounds listed in eq. (1): A_p = 1, A_pq = 1, A_pqr ≤ ε_3 p, A_pqrs ≤ ε_4 p³q; "The fourth inequality with ε_4 = 1 was established by Bloom [5]. We use a simple argument from [3] to show that the inequality is true with ε_4 = ε_3." ([3] = Bateman–Pomerance–Vaughan 1984.) — [arXiv:1012.3897](https://arxiv.org/abs/1012.3897)
- **Lemma 4**: "We have ε_4 ≤ ε_3." Proof (complete): "It is known that S_1 = 2 and S_pq ≤ pq/2 … By Lemma 4 on pages 182–183 in [3], A_pqrs ≤ A_pqr · S_pq · S_p · S_1 ≤ ε_3 · p³q." (S_n = sum of absolute values of coefficients of Φ_n.) — [arXiv:1012.3897](https://arxiv.org/abs/1012.3897)
- **Lemma 1** (product formula): Φ_{p_1…p_k}(x) = f(x)·∏_{j=1}^{k-2} P_j(x), with f(x) = (1 − x^{p_1…p_k})·∏_{i=2}^{k}(1 − x^{p_2…p_k/p_i}) / ∏_{i=1}^{k}(1 − x^{p_1…p_k/p_i}) and P_j = ∏_{i=j+2}^{k} Φ_{p_1…p_j}(x^{p_{j+2}…p_k/p_i}). **Lemma 2**: H(f*) ≤ b_{k-2} = binom(k−2, ⌊(k−2)/2⌋) (proved with Sperner's theorem). **Lemma 3**: ε_k ≤ E_k = (b_{k-2} d^{k-4} / 2^{k-3}) · ∏_{j=1}^{k-2} ε_j^{k-j-1}, where d = max_{p,q,r} S_pqr/(p²qr). **Lemma 5**: d ≤ ε_3(2 − ε_3)/2. — [arXiv:1012.3897](https://arxiv.org/abs/1012.3897)
- Eq. (4) (stated "where we assumed ε_3 = 3/4"): A_pqrs ≤ (3/4)p³q, A_pqrst ≤ (135/512)p⁷q³r, A_pqrstu ≤ (18225/262144)p¹⁵q⁷r³s. "For ε_3 = 2/3 we establish constants 2/3, 2/9, 32/729, respectively." (The three fractions are garbled in text extraction; the values 2/3, 2/9, 32/729 are confirmed by my re-derivation below.) — [arXiv:1012.3897](https://arxiv.org/abs/1012.3897)
- **Theorem 1**: log ε_k ≤ 2^k log(C + o(1)), with C = ((3/4)·ε_3^{3/2}·d·ρ^{1/4})^{1/32}, ρ = ∏_{i≥0} ((2i+5)/(2i+6))^{1/2^i}, "Note that C < 1". **Theorem 4**: M_k ≤ φ(n)^{2^{k-1}/k − 1} (BPV conjecture). The numerical value C ≈ 0.9541 is the one quoted by later papers. — [arXiv:1012.3897](https://arxiv.org/abs/1012.3897); value 0.9541 quoted in [Sanna survey arXiv:2111.04034 §5.2](https://arxiv.org/abs/2111.04034) and [arXiv:1202.0257](https://arxiv.org/abs/1202.0257)
- The sequence used in the proof of Theorem 1: e_1 = e_2 = 1, e_3 = e_4 = ε_3, e_k = (b_{k-2} d^{k-4}/2^{k-3})∏_{j=1}^{k-2} e_j^{k-j-1} for k ≥ 5; eq. (18): e_5 = (3/4) ε_3 d, e_6 = (9/16) ε_3³ d² [sic]. — [arXiv:1012.3897](https://arxiv.org/abs/1012.3897)
- Inverse cyclotomic analogue, eq. (5): C_pqrs ≤ (3/4)p³q, C_pqrst ≤ (9/16)p⁷q³r (for ε_3 = 3/4; 2/3, 4/9 for ε_3 = 2/3) — note here "C_n" denotes the height of the inverse cyclotomic polynomial, not a constant. — [arXiv:1012.3897](https://arxiv.org/abs/1012.3897)
- ε_3 = 2/3 is now a theorem: Juran–Moree–Riekert–Schmitz–Völlmecke (2023) state that Zhao–Zhang's 2009 arXiv proof of the Corrected Beiter Conjecture M(p) ≤ 2p/3 "was never accepted for publication … However, in retrospect it turns out to be essentially correct, but rather sketchy at some points. Here we supply a lot more details." — [arXiv:2304.09250](https://arxiv.org/abs/2304.09250); original [Zhao–Zhang arXiv:0910.2770](https://arxiv.org/abs/0910.2770)
- M(3) = 2 (Bang; A(105) = 2), so for k = 3 the sup-ratio 2/3 = M(3)/3 is *attained* at p = 3. — [arXiv:2304.09250](https://arxiv.org/abs/2304.09250)

### Inferences
- **Derived, k = 4 from Lemma 3**: b_2 = binom(2,1) = 2, d⁰ = 1, 2^{k-3} = 2, ε_1²·ε_2 = 1 ⇒ E_4 = 2/2 = 1. So the general machinery reproduces only Bloom's constant 1 at k = 4; the published 3/4 (→ 2/3) comes solely from the ad hoc Lemma 4 (BPV's A_pqrs ≤ A_pqr·S_pq·S_p·S_1 with S_pq ≤ pq/2, S_p = p, S_1 = 2: ε_3 p · (pq/2) · p · 2 = ε_3 p³q).
- **Derived, k = 5, 6**: ε_3 = 3/4 ⇒ d ≤ (3/4)(5/4)/2 = 15/32; e_5 = (b_3/4)·d·ε_3 = (3/4)(3/4)(15/32) = 135/512 ✓.; e_6 = (b_4 d²/8)·ε_3²·ε_4 = (6/8)(27/64)(225/1024) = 18225/262144 ✓. With ε_3 = 2/3: d ≤ 4/9, e_5 = (3/4)(2/3)(4/9) = 2/9, e_6 = (3/4)(8/27)(16/81) = 32/729. Note eq. (18) prints the prefactor of e_6 as 9/16, but eq. (4)'s value 18225/262144 corresponds to prefactor 3/4 = b_4/2³ (internal typo in the paper; (4) is the consistent one).
- The published unconditional chain is therefore: C₄ = ε_4 ≤ ε_3 = 2/3 (Bzdęga 2012 Lemma 4 + Juran et al. 2023). The coordinator's "2/3 via the 2p/3 ternary bound" matches exactly; any constant < 2/3 is not in this paper.
- Because the Lemma 4 argument just multiplies the ternary height by S_pq·S_p·S_1, it loses a lot (it treats the three other factors by ℓ¹ norm), which is why 1/3, 1/4, 7/30 being provable by finer arguments is plausible and not in conflict with anything in this paper.
- Derived numerics for formula (3): ρ ≈ 0.74484; with ε_3 = 3/4, d = 15/32 I get C ≈ 0.9527; with ε_3 = 2/3, d = 4/9, C ≈ 0.9459. I could not exactly reproduce "0.9541" from formula (3) as printed (probably related to the 9/16 vs 3/4 inconsistency); irrelevant in practice since the 2017 paper supersedes it (§3).

### Gaps
- The paper gives no lower bound on ε_4 and no claim about sharpness of 3/4 or 2/3 for k = 4.
- I did not access the journal version (Acta Arith. 152 (2012) 349–359) to see whether the 9/16 typo / fraction typography was corrected; arXiv v1 is the only version on arXiv.

## 2. Bzdęga 2016 ("On a generalization of the Beiter conjecture", Acta Arith. 173, arXiv:1407.3359): the Beiter constants B_ω, lower bounds c_ω, optimality of M_n

### Takeaway
B_ω is defined as limsup_{ω(n)=ω} A_n/M_n; the paper proves A_n > (1−ε)c_ω M_n for suitable "h-growing" n with an explicit c_ω, which at ω = 4 gives only c_4 = (2/π)⁶/12 ≈ 0.00555 — far below both the published upper bound 2/3 and the user's 2/27. No exact value of B_4 is conjectured; the only conjecture is that lim B_ω^{2^{-ω}} exists.

### Cited Findings
- arXiv title is "On a generalization of Beiter Conjecture", arXiv:1407.3359v1 (12 Jul 2014); journal: Acta Arith. 173 (2016), no. 2. (Not 1211.xxxx/1301.xxxx; arXiv:1301.7174 is "Jumps of ternary cyclotomic coefficients".) — [arXiv:1407.3359](https://arxiv.org/abs/1407.3359); journal reference per [Sanna survey ref. [33]](https://arxiv.org/abs/2111.04034)
- **Theorem 1**: "For every ω ≥ 3, ε > 0 and h : R₊ → R₊ there exists an h-growing n = p_1p_2…p_ω such that A_n > (1 − ε)c_ω M_n, where M_n = ∏_{i=1}^{ω-2} p_i^{2^{ω-1-i}-1} and c_ω = (1/ω)·(2/π)^{3·2^{ω-3}}·(∏_{k=3}^{ω-1} k^{2^{ω-1-k}})^{-1}." "h-growing" means p_i ≥ h(p_1…p_{i-1}) for all i (in particular p_1 ≥ h(1) can be arbitrarily large). — [arXiv:1407.3359](https://arxiv.org/abs/1407.3359)
- "By this theorem and the already mentioned result from [3], M_n is the optimal bound on A_n. Furthermore lim_{ω→∞} c_ω^{2^{-ω}} = (2/π)^{3/8}·∏_{k≥3} k^{-2^{-k-1}} ≈ 0.71." Optimality is in the sense of a lexicographic order ≺ on exponent vectors (compared from the largest prime down): no bound b_ω·p_1^{α_1}…p_ω^{α_ω} with α ≺ exponent vector of M_n holds for all n. — [arXiv:1407.3359](https://arxiv.org/abs/1407.3359)
- Definition (p. 2): "Let us define the ωth Beiter constant in the following natural way: B_ω = lim sup_{ω(n)=ω} (A_n/M_n). For example we know that B_0 = B_1 = B_2 = 1 and 2/3 ≤ B_3 ≤ 3/4. If Corrected Beiter Conjecture is true, then B_3 = 2/3." — [arXiv:1407.3359](https://arxiv.org/abs/1407.3359)
- "For all ω we have c + o(1) < B_ω^{2^{-ω}} < C + o(1), ω → ∞, with c ≈ 0.71 and C ≈ 0.95. It would be interesting to know the asymptotics of B_ω." **Conjecture 2**: "There exists a limit lim_{ω→∞} B_ω^{2^{-ω}}." This is the only conjecture about B_ω in the paper — there is no conjectured exact value of B_4 (or B_ω for ω ≥ 4). — [arXiv:1407.3359](https://arxiv.org/abs/1407.3359)
- Method: lower-bounds L_n = max_{|z|=1}|Φ_n(z)| and uses A_n ≥ S_n/(deg Φ_n + 1) ≥ L_n/n. **Theorem 4**: L_{p_1p_2} ≥ 4(p_1−2)p_2/(π²|2a+1|) where p_1 | p_2 + 2a, |a| < p_1/2. **Theorem 10**: for every ω ≥ 3 there is h-growing n with L_n > (1−ε)c_ω n M_n. Primes are chosen inductively in residue classes via Dirichlet's theorem (Lemma 9: p ≡ r/t_0 mod n). — [arXiv:1407.3359](https://arxiv.org/abs/1407.3359)
- Introduction comment: "so far we have known no good general class of Φ_n for which A_n is close to C_ω M_n" and "All known constructions of Φ_n with large height required that most prime factors of n are of almost the same size." — [arXiv:1407.3359](https://arxiv.org/abs/1407.3359)
- Sanna's survey summary (§5.2): "Bzdęga (2016) [33] proved that for every k ≥ 3 and ε > 0 there exists n such that A(n) > (c_k − ε)M(n), where (c_k)_{k≥3} is a sequence such that c_k^{2^{-k}} converges to a constant that is about 0.71 … this last result implies that in the upper bound on A(n) the product M(n) is optimal". — [arXiv:2111.04034](https://arxiv.org/abs/2111.04034)

### Inferences
- **Derived values of c_ω** (from Theorem 1's formula): c_3 = (1/3)(2/π)³ ≈ 0.08600; **c_4 = (1/4)(2/π)⁶·3^{-1} = (2/π)⁶/12 ≈ 0.005548**; c_5 = (1/5)(2/π)^{12}·(3²·4)^{-1} ≈ 2.46·10⁻⁵; c_6 ≈ 5.05·10⁻¹⁰. So the only *published general* lower bound for the quaternary constant is B_4 ≥ c_4 ≈ 0.00555 (≈ 1/180).
- c_ω is far from sharp already at ω = 3 (c_3 ≈ 0.086 versus the true B_3 = 2/3), because the L_n/n route loses the gap between sup-norm on the circle and the height. One should expect the same at ω = 4; the user's computational M(3,5) = 10 ⇒ ratio 10/135 = 2/27 ≈ 0.0741 is ≈ 13× larger than c_4.
- With the 2014 definition (limsup over all n with ω(n) = ω, no requirement p_1 → ∞), any ratio attained for infinitely many n is a lower bound for B_ω. Kaplan's periodicity (A(nR) = A(nr) for primes R > r > n, R ≡ r mod n — as quoted in [Bachman arXiv:2602.07727](https://arxiv.org/abs/2602.07727)) shows that a quaternary value A(pqrs) with s > pqr recurs for infinitely many s, with the same M_n = p³q. Hence, *if* the extremal example for M(3,5) = 10 has (or can be moved to) s > pqr, then B_4 (2014 definition) ≥ 2/27. This is my inference, not a published statement.
- With Corrected Beiter now proved (Juran et al. 2023), B_3 = 2/3 unconditionally under both definitions (upper bound A_pqr ≤ 2p/3; lower bound from Gallot–Moree's M(p) > (2/3 − ε)p for large p, cited in Bzdęga's papers as "the constant 2/3 cannot be smaller").

### Gaps
- No published lower bound for B_4 better than c_4 ≈ 0.00555 was found (searches for 2016–2026 work citing this paper returned only ternary-focused papers: Juran et al. 2023; Bachman–Bao–Wu arXiv:2309.03422; Bachman arXiv:2602.07727 — the latter two cite Bzdęga 2012/2016 only as background). Bachman (Feb 2026) writes about order k ≥ 4: "Aside from explicitly calculating A(n) for specific values of n, almost nothing is known." — [arXiv:2602.07727](https://arxiv.org/abs/2602.07727)
- I could not check the published Acta Arith. version for differences from arXiv v1 (e.g. whether the definition of B_ω was changed to p_1 → ∞ there).

## 3. Bzdęga 2017 ("Products of cyclotomic polynomials on unit circle", Int. J. Number Theory 13, arXiv:1606.07622): redefinition of B_k with p_1 → ∞, companion constants, improved C

### Takeaway
Here B_k := limsup_{p_1→∞} A_n/M_n (a genuinely asymptotic constant, different from the 2014 definition), together with B_k^Σ, B_k^□ (ℓ²), B_k^∘ (sup on unit circle); the general upper constant improves to B_k ≤ (C+ε_k)^{2^k} with C < 0.859125, but at k = 4 the new recursion again yields only B_4 ≤ 1, so the best published B_4 upper bound remains 2/3 (via ε_4 ≤ ε_3). The unit-circle/ℓ¹ method gives B_4^Σ ≤ 1/6 (derived) — it bounds S_n, not A_n, from above.

### Cited Findings
- Definitions (§2): "B_k = limsup_{p_1→∞} A_n/M_n, B_k^Σ = limsup_{p_1→∞} (S_n/n)/M_n, B_k^□ = limsup_{p_1→∞} √(Q_n/n)/M_n, B_k^∘ = limsup_{p_1→∞} (L_n/n)/M_n, where lim sup is taken over all n = p_1p_2…p_k with p_1 < p_2 < … < p_k. Clearly, B_k^∘ ≤ B_k^Σ ≤ B_k^□ ≤ B_k for k > 0." (S_n = ℓ¹ norm of coefficients, Q_n = sum of squares, L_n = max on unit circle; L_n/n ≤ S_n/n ≤ √(Q_n/n) ≤ A_n.) — [arXiv:1606.07622](https://arxiv.org/abs/1606.07622)
- Restatement of earlier results: "(c + ε_k)^{2^k} ≤ sup_{ω(n)=k} (L_n/n)/M_n ≤ A_n/M_n ≤ (C + ε_k)^{2^k}, where c ≈ 0.71, C ≈ 0.95 … Moreover M_n gives the optimal order". — [arXiv:1606.07622](https://arxiv.org/abs/1606.07622)
- **Theorem 1**: B_2^∘ = 4/π². **Theorem 2**: (i) B_3^∘ = 1/π²; (ii) √(3/2)/π² ≤ B_3^□ ≤ √(1/12); (iii) B_3^Σ < 0.2731. Summary: order 2: B_2^∘ = 4/π², B_2^Σ = 1/2, B_2^□ = √2/2, B_2 = 1; order 3: B_3^∘ = 1/π² ≤ B_3^Σ ≤ 0.2731, √(3/2)/π² ≤ B_3^□ ≤ √(1/12) < 2/3 ≤ B_3 ≤ 3/4. — [arXiv:1606.07622](https://arxiv.org/abs/1606.07622)
- **Theorem 3**: "For n = p_1p_2…p_k we have B_k ≤ (C + ε_k)^{2^k}, where C < 0.859125 and ε_k → 0 with k → ∞" (the printed statement has a stray "M_n"). Proof (§8): Lemma 15: the ℓ¹ norm of f_n* is ≲ (2^{k-1}/k!)·n as p_1 → ∞; hence **B_k^Σ ≤ (2^{k-1}/k!)·∏_{j=1}^{k-2} (B_j^Σ)^{k-j-1}** for k ≥ 3, and **B_k ≤ binom(k−2, ⌊k/2⌋−1)·∏_{j=1}^{k-2} (B_j^Σ)^{k-j-1}**; C := lim b_k^{2^{-k}} = b_5^{1/32}·∏_{k≥6}((k−1)/k)^{2^{-k}} with b_5 = B_3^Σ/30. — [arXiv:1606.07622](https://arxiv.org/abs/1606.07622)
- Earlier ternary ℓ¹ facts recalled: "The author [2] proved that S_pqr ≤ (15/32)p²qr and if the conjecture A_pqr ≤ (2/3)p is true, then S_pqr ≤ (4/9)p²qr"; "L_pqr ≥ (8/(3π³) − ε)p²qr"; L_pq ≥ (4/π² − ε)pq. — [arXiv:1606.07622](https://arxiv.org/abs/1606.07622)
- Sanna's survey (§5.2) mentions this paper only generically ("proved several asymptotic bounds for quantities such as A(n), the sum of the absolute values of the coefficients … as p_1 → +∞ and k is fixed") and still quotes 0.9541 as the upper base constant and 0.71 as the lower one; it lists no specific value/bounds for B_4. In §5.3 it also records, for inclusion–exclusion polynomials, D_k with (C_1+o(1))^{2^k} < D_k < (C_2+o(1))^{2^k}, C_1 ≈ 0.5496, C_2 ≈ 0.9541 (Bzdęga 2013). — [arXiv:2111.04034](https://arxiv.org/abs/2111.04034); the 2013 note itself states the lower base as "approximately 0.487" for (A_ρ/M_ρ)^{2^{-k}}: [arXiv:1202.0257](https://arxiv.org/abs/1202.0257) (the survey's 0.5496 vs the arXiv v1's 0.487 is a discrepancy I did not resolve; possibly journal-version improvement)

### Inferences
- **Derived, k = 4 from Theorem 3's proof**: B_4 ≤ binom(2,1)·(B_1^Σ)²·(B_2^Σ)¹ = 2·1·(1/2) = **1**. Worse than Lemma 4 of the 2012 paper. So as of the published literature: **c_4 ≈ 0.00555 ≤ B_4 ≤ 2/3**, where the upper bound is ε_4 ≤ ε_3 = 2/3 and uses nothing asymptotic.
- **Derived**: B_4^Σ ≤ (2³/4!)·(B_1^Σ)²·B_2^Σ = (1/3)(1/2) = **1/6**, i.e. S_pqrs ≲ (1/6)·n·p³q as p → ∞, hence also B_4^∘ ≤ 1/6: the unit-circle (L_n/n) route can never prove a lower bound for B_4 above 1/6, and by Thm 10 of the 2016 paper it currently proves ≥ c_4 ≈ 0.00555.
- **Derived, k = 5**: B_5 ≤ binom(3,1)·(B_2^Σ)²·B_3^Σ < 3·(1/4)·0.2731 ≈ 0.2049 (vs. the non-asymptotic ε_5 ≤ 2/9 ≈ 0.2222 with ε_3 = 2/3, or 135/512 ≈ 0.2637 with 3/4). **k = 6**: B_6 ≤ 6·(1/2)³·(0.2731)²·(1/6) ≈ 0.00932 (vs. ε_6 ≤ 32/729 ≈ 0.0439). So the 2017 improvement starts at k = 5; k = 4 is the one order where neither general paper beats the trivial reduction to the ternary bound.
- I numerically reproduced C = (0.2731/30)^{1/32}·∏_{k≥6}((k−1)/k)^{2^{-k}} ≈ 0.859125 and c = (2/π)^{3/8}∏_{k≥3}k^{-2^{-k-1}} ≈ 0.7142. State of the art for the doubly-exponential base: 0.714 < liminf/limsup B_k^{2^{-k}} < 0.8592; existence of the limit is Conjecture 2 of the 2016 paper (open).
- With ε_3 = 2/3 now proved, B_3 = 2/3 exactly, and the chain in the 2017 summary becomes B_3^∘ = 1/π² ≤ B_3^Σ ≤ 0.2731, B_3^□ ≤ √(1/12) < B_3 = 2/3.

### Gaps
- No paper found (2016–2026) that states bounds for B_4 specifically, improves B_4 < 2/3, or improves B_4 > c_4. Web searches for citing work surfaced only ternary results. I could not query citation databases (Google Scholar/MathSciNet/zbMATH not reachable), so a non-arXiv thesis or journal-only paper could have been missed.
- Not checked: Bzdęga–Herrera-Poyatos–Moree "Cyclotomic polynomials at roots of unity" (arXiv:1611.06783) — about values Φ_n(ζ_m), not heights; unlikely to bear on B_4.

## 4. How the sup-constant C₄ = sup A(pqrs)/(p³q) relates to B_4, and what "the asymptotic constant" is

### Takeaway
Three distinct constants are in play: ε_4 (sup over all tuples = the user's C₄), B_4 in the 2014/2016 sense (limsup over n → ∞, small p allowed), and B_4 in the 2017 sense (limsup as p_1 → ∞); trivially B_4^{(2017)} ≤ B_4^{(2016)} ≤ ε_4 = C₄ ≤ 2/3, and nothing published shows equality or strictness of any of these for k = 4. The value of limsup_{p→∞} A(pqrs)/(p³q) is unknown; the published window is [≈0.00555, 2/3].

### Cited Findings
- ε_k = least constant valid for *all* tuples (sup). — [arXiv:1012.3897](https://arxiv.org/abs/1012.3897)
- B_ω = limsup_{ω(n)=ω} A_n/M_n (2014/2016 definition; no condition on p_1). — [arXiv:1407.3359](https://arxiv.org/abs/1407.3359)
- B_k = limsup_{p_1→∞} A_n/M_n (2017 definition). — [arXiv:1606.07622](https://arxiv.org/abs/1606.07622)
- Theorem 1 of the 2016 paper produces h-growing n for arbitrary h, hence with p_1 → ∞; so c_ω is a lower bound for the 2017-type constant as well. — [arXiv:1407.3359](https://arxiv.org/abs/1407.3359)
- Ternary analogue: M(p) := max_{q,r} A(pqr) exists for each p; M(3) = 2, M(5) = 3 (Bloom); Möller: M(p) ≥ (p+1)/2; Gallot–Moree disproved Beiter's (p+1)/2 for every p ≥ 11; M(p) ≤ 2p/3 (now proved). — [arXiv:2304.09250](https://arxiv.org/abs/2304.09250)
- For order ≥ 4 "almost nothing is known" beyond explicit computation; Kaplan's periodicity A(nR) = A(nr) for primes R > r > n with R ≡ r (mod n) is the main structural tool quoted. — [Bachman, arXiv:2602.07727](https://arxiv.org/abs/2602.07727)

### Inferences
- For k = 3 all three constants coincide: ε_3 = B_3 = 2/3, and the sup is attained at p = 3 (M(3)/3 = 2/3) *and* approached as p → ∞ (Gallot–Moree). (So the premise "for k = 3 the sup is only approached asymptotically" is not quite right: p = 3 attains it exactly; for 5 ≤ p the ratio M(p)/p is < 2/3, e.g. M(5)/5 = 3/5.) This coincidence is special; there is no published theorem that the sup ε_k is "governed by large p" for k ≥ 4.
- For k = 4, the user's data point M(3,5) = 10 gives ε_4 = C₄ ≥ 2/27 ≈ 0.0741 (a small-p phenomenon), while the only published lower bound valid as p → ∞ is c_4 ≈ 0.00555. Thus the answer to "what is limsup_{p→∞} A(pqrs)/(p³q)?" is: **unknown; published bounds 0.00555 ≤ B_4 ≤ 2/3** (the user's own 7/30, 1/4, 1/3 upper bounds, if valid for all tuples, would also bound B_4 and would be new relative to everything in Bzdęga's three papers and Sanna's survey).
- Heuristic reason small p and large p may differ for k = 4: M_n = p³q is highly sensitive to p, and at p = 3 integrality/rounding effects are large (e.g. ternary A(3qr) ≤ 2 = 2p/3 exactly), so the sup could be attained at tiny p while the p → ∞ limsup is a different (smaller or larger) number. Nothing published decides this.
- Structural barrier visible in the literature: every general upper-bound argument for k ≥ 4 (BPV, Bzdęga 2012 Lemmas 1–4, 2017 Lemma 14–15) factors Φ_n into a bounded-height series times lower-order cyclotomic polynomials in powers of x and then uses height ≤ H(f)·∏ S(Q_i) — an ℓ¹ × ℓ^∞ Young-type inequality that ignores cancellation between factors; all lower bounds go through L_n/n on the unit circle, capped by B_4^Σ ≤ 1/6 (derived) and in practice at c_4. The gap between the two mechanisms (factor ~120 at k = 4) is the "barrier" to a sharp constant; no paper claims a method for a sharp B_4.

### Gaps
- No published conjecture for the exact value of B_4 or ε_4 exists in the sources read (the "generalized Beiter conjecture" of the 2016 paper is only: lim B_ω^{2^{-ω}} exists).
- Whether C₄ = ε_4 is attained at small p (like p = 3) or only asymptotically is not addressed anywhere I could find.
- Whether 2/27 is exceeded for larger p (i.e. values of sup_{r,s} A(pqrs)/(p³q) for p ≥ 5) is not in Bzdęga's papers or Sanna's survey; needs computation or other sources (outside this note's scope).
