# Lower bounds and extremal numerical data for the height of Φ_pqrs (as of 19 Dec 2026)

Notation: p<q<r<s odd primes, A(n) = height of Φ_n, M_4 = p³q, M(p,q) = max_{r,s} A(pqrs),
C₄ = sup A(pqrs)/(p³q) over all quadruples. "Repo" = the user's repository /home/user/math.
Three kinds of statement are kept apart below: **[PUBLISHED]**, **[REPO]** (the user's own notes/data,
not published), **[OWN COMPUTATION]** (done by me in this session; code at the end of the last section).

Hosts I could not open (network allowlist): oeis.org, studenttheses.universiteitleiden.nl,
cecm-www.dcr.sfu.ca (Arnold–Monagan data), emis/eudml (Kaplan's Integers paper). For these I only
have search snippets or second-hand quotations, and say so where it matters.

## 1. What is the best *published* lower bound for A(pqrs)/(p³q), and which paper proves p³q is the right order?

### Takeaway
The paper is Bzdęga, "On a generalization of the Beiter conjecture" (Acta Arith. 173 (2016) 133–140, arXiv:1407.3359): for every ε there are p<q<r<s (each prime arbitrarily large compared with the product of the previous ones) with A(pqrs) > (1−ε)·c₄·p³q, c₄ = (1/4)(2/π)⁶/3 = 16/(3π⁶) ≈ 0.00555. I found no published constant for four primes larger than this, and no published table of quaternary heights or of M(p,q); the survey of Sanna lists none.

### Cited Findings
- Theorem 1 of Bzdęga 2016: for every ω ≥ 3, ε > 0 and h: R₊→R₊ there is an "h-growing" n = p₁⋯p_ω (p_i ≥ h(p₁⋯p_{i−1})) with A_n > (1−ε)c_ω M_n, where M_n = ∏_{i≤ω−2} p_i^{2^{ω−1−i}−1} and c_ω = (1/ω)(2/π)^{3·2^{ω−3}} (∏_{k=3}^{ω−1} k^{2^{ω−1−k}})^{−1}; lim c_ω^{2^{−ω}} ≈ 0.71. For ω = 4 this is M_n = p³q and c₄ = (1/4)(2/π)⁶·(1/3) ≈ 0.00555 (my arithmetic from the stated formula) — [arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)
- Method of that paper: A_n ≥ S_n/(deg Φ_n+1) ≥ L_n/n with L_n = max_{|z|=1}|Φ_n(z)|; Theorem 10 proves L_n > (1−ε)c_ω n M_n by induction, choosing each new prime in a residue class mod the previous product so that |Φ_n(e^{ix})| is large near a zero of the previous factor (Lemma 9: L_{np} > (1−ε) L_n · np/(π(ω+1)D_n) for large p in a suitable class mod n; Theorem 5: D_n ≈ (n/2)/(L_{p₁}L_{p₁p₂}⋯L_{p₁⋯p_{ω−1}})). The binary input is L_{pq} ≥ 4(p−2)q/(π²|2a+1|) (Theorem 4) — [arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)
- The same paper says explicitly that before it "we have known no good general class of Φ_n for which A_n is close to C_ω M_n", that it "has not been even known if M_n gives the optimal order", and that "all known constructions of Φ_n with large height required that most prime factors of n are of almost the same size" — [arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)
- It defines the ω-th Beiter constant B_ω = limsup_{ω(n)=ω} A_n/M_n (no condition p₁→∞ in this paper), notes B₀=B₁=B₂=1, 2/3 ≤ B₃ ≤ 3/4, and c+o(1) < B_ω^{2^{−ω}} < C+o(1) with c≈0.71, C≈0.95 — [arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)
- Bzdęga's later paper "Products of cyclotomic polynomials on unit circle" (arXiv:1606.07622; Int. J. Number Theory 13 (2017)) **redefines** B_k = limsup_{p₁→∞} A_n/M_n (and B_k^Σ, B_k^◦ for S_n/n and L_n/n) with the limsup taken as the smallest prime tends to infinity. Its theorems are for k = 2, 3 (B₂^◦ = 4/π², B₃^◦ = 1/π², √(3/2)/π² ≤ B̄₃ ≤ √(1/12), B₃^Σ < 0.2731, 2/3 ≤ B₃ ≤ 3/4) and a general upper bound B_k ≤ (C+ε_k)^{2^k} with C < 0.859125. It states no separate numerical bound for k = 4 (I grepped the full text for k=4 / pqrs statements and found none) — [arXiv:1606.07622](https://arxiv.org/pdf/1606.07622)
- That 2017 paper summarises the 2012/2016 results as (c+ε_k)^{2^k} ≤ sup_{ω(n)=k} (L_n/n)/M_n ≤ A_n/M_n ≤ (C+ε_k)^{2^k}, c≈0.71, C≈0.95 — [arXiv:1606.07622](https://arxiv.org/pdf/1606.07622)
- Sanna's survey (Section 4, "Higher order cyclotomic polynomials") says "There are few specific results regarding cyclotomic polynomials of order greater than three" and lists only: Bloom 1968, A(pqrs) ≤ p(p−1)(pq−1); Kaplan 2010, Φ_{3·5·31·s} flat for s ≡ −1 (mod 465); and Bzdęga 2012, A(pqrs) ≤ (3/4)p³q, A(pqrst) ≤ (135/512)p⁷q³r, A(pqrstu) ≤ (18225/262144)p¹⁵q⁷r³s. Section 5.2 cites Bzdęga 2016 only as "A(n) > (c_k−ε)M(n) … c_k^{2^{−k}} converges to about 0.71". No lower constant for k=4 other than c₄ and no table of quaternary heights appears — [arXiv:2111.04034](https://arxiv.org/pdf/2111.04034)
- Bzdęga 2012 (the upper-bound paper) has A_pqrs ≤ ε₄p³q with ε₄ ≤ ε₃ via A_pqrs ≤ A_pqr·S_pq·S_p·S_1; it attributes ε₄ = 1 to Bloom — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)
- Bachman–Bao–Wu (arXiv:2309.03422v2, 2025) and Bachman (arXiv:2602.07727, Feb 2026, per search snippet) concern which heights occur for *ternary* Φ_pqr; neither treats four primes — [arXiv:2309.03422](https://arxiv.org/pdf/2309.03422)

### Inferences
- c₄ = 16/(3π⁶): unwinding the induction, c₄ = c₃·(2/π³) with c₃ = 8/(3π³) ≈ 0.086 (the paper's L_pqr ≥ (8/(3π³)−ε)p²qr, quoted in arXiv:1606.07622). The number 0.0055 in the repo's overview note agrees.
- Bzdęga's constant is far from what small examples give. Already A(3·5·7·11) = 3 gives 3/135 ≈ 0.022 = 4·c₄, and the repo's M(3,5) = 10 gives 2/27 ≈ 0.0741 ≈ 13.4·c₄. The value of the 2016 theorem is the *order* (p³q cannot be replaced by anything lexicographically smaller, for h-growing tuples and all ω), not the constant.
- With the **2016 definition** of B₄ (limsup over all n with ω(n)=4), periodicity (next section) turns every single computed value into infinitely many n with the same p,q,r: so B₄ ≥ A(pqrs₀)/(p³q) for any one quadruple with s₀ > pqr − φ(pqr). Hence B₄(2016 def.) ≥ 2/27 follows from one verified value such as A(3·5·71·1039) = 10. I did not find this remark in print. With the **2017 definition** (p₁→∞) it says nothing, and the only known lower bound is c₄ ≈ 0.0055.
- Possible small improvement of c₄ (not in print, not checked): the 2017 paper improves L_pqr/n from 8/(3π³)p ≈ 0.086p to 1/π² p ≈ 0.101p (B₃^◦ = 1/π²). If the extremal ternary configuration could be fed into Lemma 9 of the 2016 paper one would expect about (1/π²)(2/π³) = 2/π⁵ ≈ 0.0065. This is speculation; it changes nothing at the scale of 2/27.

### Gaps
- I could not open Kaplan's Integers paper, the Arnold–Monagan data site/paper, the 2024 Leiden master's thesis (search snippet: it has a section on quaternary polynomials "giving a bound"; content unverified), or OEIS. I therefore cannot exclude that a table of A(pqrs) values with ratio statistics exists there. Search snippets did not show any.
- Whether the journal version of Bzdęga 2016 differs from arXiv v1 in the constant was not checked (the MPG open-access PDF exists but was not fetched).

## 2. Is M(p,q) finite, and what periodicity results exist for order four?

### Takeaway
M(p,q) is finite by Bloom (1968) / Felsch–Schmidt / Justin / Bateman–Pomerance–Vaughan (bounds independent of r, s). Published periodicity is only in the *largest* prime: Kaplan 2010 (s ≡ t mod n, s,t > n) and Elder 2012 (s ≡ ±t mod n, s,t > n−φ(n)). I found no published periodicity of A(pqrs) in r, and no published value of any M(p,q).

### Cited Findings
- Bloom (1968): A(pqrs) ≤ p(p−1)(pq−1); Felsch–Schmidt (1968) and Justin (1969): A(n) has an upper bound independent of the two largest prime factors; Bateman–Pomerance–Vaughan (1984): A(n) ≤ M(n) — [Sanna, arXiv:2111.04034](https://arxiv.org/pdf/2111.04034)
- Kaplan 2010 (as quoted by Elder, Theorem 19): for a positive integer n and primes n < s < t with s ≡ t (mod n), the coefficient sets agree, V_{ns} = V_{nt} — [Elder, arXiv:1207.5811](https://arxiv.org/pdf/1207.5811)
- Elder, Theorem 21 (signed periodicity): n < s < t, s ≡ −t (mod n) ⇒ V_{ns} = −V_{nt}. Theorem 23: the same for n−φ(n) < s < t, s ≡ ±t (mod n). Corollary 24: if t > n−φ(n) and s ≡ ±t (mod n) then V_{ns} ⊆ ±V_{nt}, so A(ns) ≤ A(nt) — [arXiv:1207.5811](https://arxiv.org/pdf/1207.5811)
- Flat quaternary families: Kaplan — A(3·5·31·s) = 1 for s ≡ −1 (mod 465); Elder Theorem 47 — Φ_pqrs is flat when q ≡ −1 (mod p), r ≡ ±1 (mod pq), s ≡ ±1 (mod pqr); Elder Theorem 50 — the natural order-5 extension is never flat — [arXiv:1207.5811](https://arxiv.org/pdf/1207.5811), [arXiv:2111.04034](https://arxiv.org/pdf/2111.04034)
- [REPO] The user's note proves a two-free-prime coefficient formula and reduces max_{r,s} A(pqrs) to a finite pattern search (Farey cells); it states "We are not aware of any exact value of M(p,q) in the literature; the survey lists none" — file /home/user/math/notes/quaternary-heights/quaternary-heights.tex (unpublished; no URL)

### Inferences
- For fixed p,q,r the set {A(pqrs) : s prime} is finite and computable: classes s mod pqr for s > pqr−φ(pqr), plus finitely many small s. This is what the repo's `ms.c` does.
- Consequently sup and limsup (over n with p fixed) coincide for each fixed (p,q): every value of A(pqrs) with s > pqr − φ(pqr) recurs for infinitely many s.

### Gaps
- No published statement that max_s A(pqrs) depends only on r mod pq for large r (the repo conjectures it and proves it in effect for (3,5), (3,7) through the cell search).
- Exact wording of Kaplan's 2010 theorems not read first-hand.

## 3. Which tuples give the largest known A(pqrs)/(p³q)? Is 2/27 attained elsewhere or exceeded?

### Takeaway
2/27 is attained by at least three pairs, all with p = 3: (3,5) with A = 10, (3,7) with A = 14, (3,11) with A = 22, i.e. A = 2q each time; I verified one maximiser for each by an independent direct computation. Nothing in the repo data, in my computations (≈76 500 quadruples by brute force plus ≈80 exact max-over-s runs), or in the literature I could read exceeds 2/27; for p ≥ 5 the best ratios found are 0.049 (5,7), 0.041 (5,13), 0.028 (7,11), 0.025 (11,13), 0.019 (17,19), but those searches are far from exhaustive.

### Cited Findings
- [PUBLISHED] Small quaternary heights exist implicitly in OEIS (A160338 = height of Φ_n for every n; A013594 = least n with ±k as a coefficient; A136418 = least n with height k; A117318 = flat n of order four; A160341 = heights for products of the first k odd primes, "1, 1, 2, 3, 23, 532"). None is organised by (p,q) or by the ratio A/(p³q) (search snippets only; OEIS not reachable) — [OEIS A160338](https://oeis.org/A160338), [OEIS A013594](https://oeis.org/A013594), [OEIS A136418](https://oeis.org/A136418), [OEIS A117318](https://oeis.org/A117318), [OEIS A160341](https://oeis.org/A160341)
- [PUBLISHED] Arnold–Monagan's computations target record heights for n with many prime factors (first n with A(n) > n is 1 181 895 with A = 14 102 773; thresholds n^c for c ≤ 4), and found flat polynomials of orders three and four; the search snippets show no order-4 maximum table (paper and data site not reachable) — [Arnold–Monagan poster/paper, CECM](https://cecm-www.dcr.sfu.ca/personal/monaganm/papers/CycloHeights.pdf)
- [PUBLISHED] Sanna's survey gives no numerical lower data for order four — [arXiv:2111.04034](https://arxiv.org/pdf/2111.04034)
- [REPO] Proved in Lean with `native_decide`: M(3,5) = 10 (attained at 3·5·71·1039, coefficient 157039) and M(3,7) = 14 (attained at 3·7·139·4801, coefficient 3381155). Search lower bounds: (3,11) ≥ 22 (r<260), (3,13) ≥ 25 (r<520), (3,17) ≥ 33, (3,19) ≥ 37, (5,7) ≥ 43 (r<200), (5,11) ≥ 43 (r<130), (7,11) ≥ 104 (r<90). Repo conjecture: M(3,11) = 22, M(3,13) = 25, maxima at r² ≡ 1, r ≢ ±1 (mod pq) — /home/user/math/README.md and notes/quaternary-heights (unpublished; no URL)

**[OWN COMPUTATION] A. Independent direct verification** (my own program `myh.c`: Φ_n = ∏_{d|n}(1−x^d)^{μ(n/d)} as a power series to degree φ(n)/2, 64-bit integers; itself cross-checked against exact polynomial long division in pure Python for 105, 1155, 15015, 3·5·7·43, 3·5·11·97, 3·7·13·197):

| n = p·q·r·s | A(n) | A/(p³q) | remark |
|---|---|---|---|
| 3·5·7·11 = 1155 | 3 | 0.0222 | smallest quaternary n |
| 3·5·7·13, 3·5·7·17, 3·5·11·17, 3·5·11·19 | 4, 5, 6, 7 | up to 0.0519 | |
| 5·7·11·17, 5·7·13·23 | 9, 14 | 0.0103, 0.0160 | |
| 3·5·71·1039 | 10 | **2/27 = 0.07407** | agrees with repo (same exponent 157039) |
| 3·7·139·4801 | 14 | **2/27** | agrees with repo (same exponent 3381155) |
| 3·11·109·5521 | 22 | **2/27** | 5521 ≡ −1673 (mod 3597), the class found by the repo's `ms` |
| 3·13·53·443 | 25 | 0.0712 | 2q−1 |
| 3·17·137·1597 | 33 | 0.0719 | 2q−1 |
| 3·19·151·3571 | 37 | 0.0721 | 2q−1 |
| 3·23·47·17341 | 44 | 0.0709 | 2q−2; new pair, class from `ms` |
| 5·7·59·2129 and 5·7·251·7759 | 43 | 0.0491 | |
| 5·13·53·23131 | 66 | 0.0406 | |
| 7·11·47·10691 | 104 | 0.0276 | |
| 11·13·37·449 | 429 | 0.0248 | |
| 11·19·41·71 | 551 | 0.0218 | |
| 17·19·53·89 | 1732 | 0.0186 | |
| 17·29·41 (ternary sanity check) | 10 | — | matches the known M(17) example |
| 3·5·31·929 | 1 | — | matches Kaplan's flat family |

**[OWN COMPUTATION] B. Brute force over all quadruples with n = pqrs ≤ 2·10⁶** (76 481 quadruples, my own `scan.c`, direct heights). Largest ratio per (p,q), best pairs only:
(3,5): 10 at (71,1039), 0.0741 · (3,13): 25 at (53,443), 0.0712 · (3,7): 13, 0.0688 · (3,11): 20, 0.0673 · (3,23): 36, 0.0580 · (5,7): 38 at (41,479), 0.0434 · (5,17): 76 at (73,229), 0.0358 · (5,23): 101 at (83,103), 0.0351 · (5,13): 54, 0.0332 · (7,23): 182 at (37,109), 0.0231 · (11,19): 551 at (41,71), 0.0218 · (7,11): 80, 0.0212 · (11,13): 340 at (37,61), 0.0197 · (17,19): 1732 at (53,89), 0.0186. No quadruple with n ≤ 2·10⁶ exceeds 2/27; the only one reaching it is 3·5·71·1039.

**[OWN COMPUTATION] C. Exact max over all primes s for fixed (p,q,r)**, using the repo's `ms.c` (so this part is *not* independent of the repo's code; the maximisers in table A were then confirmed by my direct program). New runs:
- (3,11), r = 307 (≡ 10 mod 33): 22. Supports M(3,11) = 22 one step beyond the repo's r < 260.
- (3,23), r ∈ {29,…,97, 113}: max 44 at r = 47 (≡ −22 mod 69, the class with r² ≡ 1); others ≤ 36. 44 = 2q−2, ratio 0.0709 < 2/27.
- (5,7), r ∈ {181, 211, 223, 239, 251}: 43, 16, 39, 43, 43. The value 43 now occurs at r = 59, 181, 239, 251 and is never exceeded for r ≤ 251: a plateau, not "still rising". 181, 239, 251 ≡ ±6 (mod 35), i.e. r² ≡ 1; 59 is not in that class.
- (5,11), r ∈ {131,137,139,149,199}: 29, 25, 35, 39, 31 (repo max 43 stands).
- (5,13), r ≤ 61: max 66 at r = 53 (ratio 0.0406).
- (7,11), r ∈ {97,101,103,113,127,131,137}: 72, 86, 71, 80, 84, 65, 98 (repo max 104 at r = 47 stands; ratio 0.0276).
- (7,13), r ≤ 47: max 79 at r = 47 (0.0177).
- (11,13), r ≤ 67: 74, 108, 55, 61, 134, **429** (r=37), 154, 70, 104, 144, 367 (r=59), 354 (r=61), 127; best ratio 429/17303 = 0.0248.
- (13,17), r ∈ {19,23,29,31,37,41,43,47}: 140, 115, 156, 128, 92, 306, 491, 425; best ratio 491/37349 = 0.0131 (r = 43, class s ≡ ±56 mod 9503; the class value 491 was not re-verified by the direct program). (17,19), r ∈ {23,29}: 204, 250 (≤ 0.0027). These r are too small to be informative (brute force already found 1732 for (17,19) at r = 53); the values are still rising with r.

### Inferences
- **Pattern for p = 3:** best known A(3qrs) is 2q for q = 5, 7, 11 and 2q−1, 2q−1, 2q−1, 2q−2 for q = 13, 17, 19, 23 (the last four from non-exhaustive searches). So in all data max_{r,s} A(3qrs) ≤ 2q, i.e. A/(p³q) ≤ 2/27 with equality exactly when 2q is reached. A natural conjecture consistent with everything computed: M(3,q) ≤ 2q for all q, hence sup over p = 3 equals 2/27. It is proved only for q = 5, 7 (repo). Not in the literature.
- **2/27 is therefore not special to (3,5)**: it is the common value 2q/(27q) for the three smallest q. It is a lower bound for C₄ and, by periodicity, for Bzdęga's 2016-style limsup B₄.
- **p ≥ 5:** all ratios found are below 2/27, and for (5,7) the search has plateaued at 43/875 ≈ 0.049. In the data the best ratio decreases with p (0.074, 0.049, 0.028, 0.025, 0.019 for p = 3, 5, 7, 11, 17), but the search depth in r also decreases sharply with p (cost ≈ (pqr)³), so this is weak evidence. It does not support the idea that the ratio *grows* with p toward a larger asymptotic constant; equally it cannot rule it out.
- Large heights at larger p come from quadruples whose primes are of comparable size (17·19·53·89, 11·19·41·71, 11·13·37·449), in line with Bzdęga's remark that the classical constructions use primes "of almost the same size"; his h-growing construction (each prime astronomically larger than the previous product) guarantees only 0.0055.
- If C₄ is defined as a sup over all quadruples, the best lower bound I can document is **C₄ ≥ 2/27**, from the user's (unpublished) examples; the best *published* explicit statement is Bzdęga's c₄ ≈ 0.0055, although tiny published values (A(1155) = 3 ⇒ 0.022; A(3135) = 7 ⇒ 0.052) already beat c₄.

### Gaps
- No exhaustive determination of M(p,q) beyond (3,5), (3,7). In particular unknown: whether A(3·13·r·s) = 26, A(3·17·r·s) = 34 etc. occur for larger r; whether M(5,7) = 43.
- Whether sup_{r,s} A(pqrs)/(p³q) exceeds 2/27 for some p ≥ 5 is open; my searches reach only r ≲ 250 (p=5), r ≲ 140 (p=7), r ≤ 67 (p=11), r ≤ 31–53 (p ≥ 13).
- OEIS term lists were not readable; the A013594-type values in table A are from my computation, not quoted from OEIS.
- A run of max_s A(17·19·53·s) (≈ 4 min) was not done for time reasons.

## 4. Does the ratio grow with p toward an asymptotic constant; which explicit families achieve large quaternary heights?

### Takeaway
The only explicit family in the literature with A(pqrs) ≫ p³q is Bzdęga's 2016 inductive construction (residue-class choice of each prime, constant 0.0055, valid with p→∞ and h-growing primes). Nothing published determines or even conjectures the limsup of A(pqrs)/(p³q) as p→∞; the known window for that asymptotic constant is [0.0055, ε₃] = [0.0055, 2/3] in print (Bzdęga 2012 + the proved 2p/3 ternary bound), and the numerical evidence for larger p is too thin to say whether the true constant is above or below 2/27.

### Cited Findings
- Bzdęga 2016: construction works for h-growing n, in particular with p₁ → ∞; the lower constant c₄ = 16/(3π⁶) — [arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)
- Bzdęga 2017 defines B_k with limsup as p₁→∞ and proves results for k ≤ 3 and a general upper bound (C < 0.859125 in B_k ≤ (C+ε_k)^{2^k}); for the ternary case the analogous asymptotic constant satisfies 2/3 ≤ B₃ ≤ 3/4 (now 2/3 by the proof of the corrected Beiter conjecture), and the lower bound 2/3 there comes from Gallot–Moree families with p→∞ — [arXiv:1606.07622](https://arxiv.org/pdf/1606.07622)
- Upper side in print: A(pqrs) ≤ ε₃p³q (Bzdęga 2012, Lemma 4), stated as 3/4 in Sanna's survey; with ε₃ = 2/3 (Juran–Moree–Riekert–Schmitz–Völlmecke, arXiv:2304.09250, as cited in the repo) this is 2/3 — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897), [arXiv:2111.04034](https://arxiv.org/pdf/2111.04034)

### Inferences
- In the ternary case the sup over fixed p (M(p)/p ≤ 2/3) is approached only as p→∞. For four primes the situation in the data is the opposite so far: the largest ratio occurs at the smallest p. Whether that persists is unknown.
- The quantities sup (C₄), limsup over all n (2016 B₄) and limsup as p→∞ (2017 B₄) must be kept apart: 2/27 bounds the first two from below, not the third.

### Gaps
- No source gives the value of, or a conjecture for, limsup_{p→∞} A(pqrs)/(p³q).
- No heuristic or probabilistic model for the size of M(p,q) was found.

## Code used for the own computations

Scratch directory (not in the repo): /tmp/claude-0/s/407604705001/scratchpad

`myh.c` (direct height, any squarefree odd n given by its primes):
```c
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  int k=argc-1; long long pr[8]; long long n=1,phi=1;
  for(int i=0;i<k;i++){pr[i]=atoll(argv[i+1]); n*=pr[i]; phi*=pr[i]-1;}
  long long N=phi/2+1; long long *a=calloc(N,sizeof(long long)); a[0]=1;
  for(int pass=0;pass<2;pass++)
   for(int mask=0;mask<(1<<k);mask++){
    long long d=1; int bits=0; for(int i=0;i<k;i++) if(mask>>i&1){d*=pr[i];bits++;}
    int mu = ((k-bits)%2==0)?1:-1;      /* mu(n/d) */
    if(d>=N) continue;
    if(pass==0 && mu==1){ for(long long i=N-1;i>=d;i--) a[i]-=a[i-d]; }   /* times (1-x^d) */
    if(pass==1 && mu==-1){ for(long long i=d;i<N;i++) a[i]+=a[i-d]; }     /* divided by (1-x^d) */
   }
  long long mx=0,mi=0,at=0; for(long long i=0;i<N;i++){ long long v=a[i]; if(v>mx)mx=v; if(v<mi)mi=v; if(llabs(v)>llabs(a[at])) at=i; }
  printf("n=%lld phi=%lld height=%lld (max %lld, min %lld) first at exponent %lld\n",n,phi,mx>-mi?mx:-mi,mx,mi,at);
}
```
`scan.c`: the same routine in a loop over all odd primes p<q<r<s with pqrs ≤ 2·10⁶, printing the maximum per (p,q) (about 2 minutes on one core). Python cross-check: Φ_{mp}(x) = Φ_m(x^p)/Φ_m(x) by exact integer long division, starting from x−1. Max-over-s runs: the repo's `notes/quaternary-heights/code/ms.c`, compiled with `gcc -O3 -march=native -fopenmp`, called as `./ms p q r` (4 cores; about 10 minutes in total for all runs listed).
