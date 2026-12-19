# Published upper bounds on A(pqrs)/(p³q) (cyclotomic polynomials of order four), as of December 2026

Access note: arxiv.org PDFs were read in full text (pdftotext). Hosts blocked in this session: export.arxiv.org,
studenttheses.universiteitleiden.nl, hdl.handle.net, pub.math.leidenuniv.nl, thesis.library.caltech.edu. Two theses
(Alhashemi 2024, Lu 1968) could therefore only be seen through search snippets; see Gaps.

## What exactly is Bzdęga's 2012 theorem for k = 4, and how does the ternary constant enter?

### Takeaway
The four-prime statement is not a numbered theorem: it is display (4) of the introduction, "A_pqrs ≤ (3/4)p³q", proved as
Lemma 4 ("ε₄ ≤ ε₃") by a one-line argument A_pqrs ≤ A_pqr·S_pq·S_p·S_1 ≤ ε₃·p³q. The ternary constant enters linearly and
unchanged, and Bzdęga himself already records the constant 2/3 conditionally on ε₃ = 2/3.

### Cited Findings
- Paper: B. Bzdęga, "On the height of cyclotomic polynomials", Acta Arith. 152 (2012), 349–359, DOI 10.4064/aa152-4-2; arXiv:1012.3897v1 (17 Dec 2010). — [arXiv PDF](https://arxiv.org/pdf/1012.3897), [IMPAN page](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/152/4/83167/on-the-height-of-cyclotomic-polynomials)
- Intro, display (1): "For ω(n) ≤ 4 the following bounds are known: A_p = 1, A_pq = 1, A_pqr ≤ ε₃p, A_pqrs ≤ ε₄p³q." — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)
- Intro: "Presently it is known that one can take ε₃ = 3/4 (see [1, 4, 6]) and that one cannot replace ε₃ by a constant smaller than 2/3 (see [7]). It is strongly believed that the estimate holds with ε₃ = 2/3 (J. Zhao and X. Zhang [14], preprint)." — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)
- Intro: "The fourth inequality with ε₄ = 1 was established by Bloom [5]. We use a simple argument from [3] to show that the inequality is true with ε₄ = ε₃." ([3] = Bateman–Pomerance–Vaughan, [5] = Bloom 1968.) — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)
- Definition: "By ε_k we denote the smallest positive real number for which the inequality A_{p1...pk} ≤ ε_k M_k holds with any distinct primes p1,...,pk", with M_k = ∏_{i=1}^{k−2} p_i^{2^{k−i−1}−1} (so M_4 = p³q). — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)
- Display (4), stated after Theorems 1–4: "In the proof of Theorem 1 we also establish the following bounds: A_pqrs ≤ (3/4)p³q, A_pqrst ≤ (135/512)p⁷q³r, A_pqrstu ≤ (18225/262144)p¹⁵q⁷r³s, where we assumed ε₃ = 3/4. For ε₃ = 2/3 we establish constants 2/3, 2/9, 32/729 respectively." — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)
- Lemma 4: "We have ε₄ ≤ ε₃. Proof. It is known that S_1 = 2 and S_pq ≤ pq/2 (see [5] …). By Lemma 4 on pages 182–183 in [3], A_pqrs ≤ A_pqr S_pq S_p S_1 ≤ ε₃·p³q." (S_n = sum of absolute values of the coefficients of Φ_n.) — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)
- The main theorem (Theorem 1) is only asymptotic in k: "log ε_k ≤ 2^k log(C + o(1))", with C defined in (3) via ε₃, d = max S_pqr/(p²qr) and ρ; Lemma 3 gives the recursion ε_k ≤ E_k used for k ≥ 5 (k = 4 is a base case via Lemma 4, k = 3 via the ternary bound). Concluding remarks: "It is proved that ε₃ ∈ [2/3, 3/4] … In the case ε₃ = 3/4 … C ≈ 0.953. If the Corrected Beiter Conjecture holds, then C ≈ 0.946." — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)
- The same paper gives the inverse-cyclotomic analogue (5): C_pqrs ≤ (3/4)p³q for ε₃ = 3/4, and constant 2/3 for ε₃ = 2/3. — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)
- Pre-Bzdęga bound: Bloom (1968) proved A(pqrs) ≤ p(p−1)(pq−1) for odd primes p<q<r<s (as quoted by Sanna; Bzdęga summarises it as ε₄ = 1). — [Sanna survey, arXiv:2111.04034, §4](https://arxiv.org/pdf/2111.04034)

### Inferences
- The (3/4)p³q bound uses nothing four-prime-specific beyond the BPV submultiplicativity lemma and the crude inputs S_p = p, S_pq ≤ pq/2, S_1 = 2. The loss is entirely in replacing a signed convolution by a product of ℓ¹-norms, so any argument exploiting cancellation (as the in-house 1/3, 1/4, 7/30 proofs presumably do) is a genuinely different method, not a refinement of Bzdęga's.
- "2/3" for order four is literally in print since 2010/2012, but only conditionally ("For ε₃ = 2/3 we establish constants 2/3, …"). It became unconditional when the Corrected Beiter Conjecture was proved (see third question); no source I found restates it as an unconditional theorem.
- Because ε₄ is a supremum over all prime 4-tuples, ε₄ = sup A(pqrs)/(p³q) is exactly the user's C₄; the only upper information Bzdęga publishes on it is ε₄ ≤ ε₃ (≤ 3/4 then, ≤ 2/3 now).

### Gaps
- I read the arXiv v1 text, not the Acta Arithmetica final version; numbering/wording of (4) and Lemma 4 in the journal version was not checked (impan.pl not fetched).
- Bloom's original paper (Amer. Math. Monthly 75 (1968)) was not consulted; its bound is quoted second-hand.

## Has anyone published a constant below 2/3 (or below 3/4) for A(pqrs)/(p³q)?

### Takeaway
No. In everything I could read (Bzdęga 2012, Bzdęga 2014/2016, Sanna's 2021/2022 survey, Juran et al. 2023, Bachman et al. 2023–2026) and in every search, the only explicit general upper constants for order four are 1 (Bloom/BPV), 3/4 (Bzdęga 2012) and the conditional-then-unconditional 2/3; I found no published constant below 2/3. One unread source (a 2024 Leiden bachelor thesis with a section "Bounds on Quaternary Cyclotomic Polynomials") could not be checked and is the only residual risk I identified.

### Cited Findings
- Sanna's survey (arXiv v2 15 Dec 2021; Expo. Math. 40 (2022), 469–494), §4 "Higher order cyclotomic polynomials": "There are few specific results regarding cyclotomic polynomials of order greater than three. Bloom (1968) proved that, for odd prime numbers p<q<r<s, it holds A(pqrs) ≤ p(p−1)(pq−1). … Furthermore, Bzdęga (2012) proved the upper bounds A(pqrs) ≤ (3/4)p³q, A(pqrst) ≤ (135/512)p⁷q³r, A(pqrstu) ≤ (18225/262144)p¹⁵q⁷r³s for all odd prime numbers p<q<r<s<t<u." No improved constant and no mention of the 2/3 variant. — [arXiv:2111.04034](https://arxiv.org/pdf/2111.04034)
- Bzdęga, "On a generalization of the Beiter conjecture" (Acta Arith. 173 (2016), 133–140; arXiv:1407.3359, 12 Jul 2014) gives no new upper bound; it cites the 2012 paper as "A_n ≤ C_ω M_n, where C_ω^{2^{−ω}} converges to approximately 0.95" and proves a lower bound (Theorem 1). — [arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)
- Juran–Moree–Riekert–Schmitz–Völlmecke (arXiv:2304.09250, 18 Apr 2023): the stated applications of M(p) ≤ 2p/3 are ternary only — "The bound M(p) ≤ 2p/3 allows us to improve some bounds of Bzdęga from 2010 for ternary cyclotomic coefficients" (Section 4 "Improvement of some bounds of Bzdęga", ref. [8] = Bounds on ternary cyclotomic coefficients, Acta Arith. 144 (2010)). Full-text grep finds no occurrence of pqrs / order four / p³q. — [arXiv:2304.09250](https://arxiv.org/pdf/2304.09250)
- Bachman–Bao–Wu, "A note on heights of cyclotomic polynomials" (arXiv:2309.03422v2, 3 Mar 2025) and Bachman, "On heights and diameters of ternary cyclotomic and inclusion-exclusion polynomials" (arXiv:2602.07727, 7 Feb 2026) are ternary; order four appears only in the reference to Kaplan's flat-polynomial paper. — [arXiv:2309.03422](https://arxiv.org/html/2309.03422v2), [arXiv:2602.07727](https://www.arxiv.org/pdf/2602.07727)
- Kaplan, "Flat cyclotomic polynomials of order four and higher" (Integers 10 (2010), A30) concerns flatness (Φ_{3·5·31·s} flat for s ≡ −1 mod 465), not general height bounds, per Sanna's summary. — [arXiv:2111.04034 §4](https://arxiv.org/pdf/2111.04034), [Integers paper](https://emis.univie.ac.at/journals/INTEGERS/papers/k30/k30.pdf)
- W. Alhashemi, "On coefficients of cyclotomic polynomials", BSc thesis, Leiden, 28 June 2024, supervisor E. Rosu: has a §3.4 "Bounds on Quaternary Cyclotomic Polynomials"; search snippets say it reduces quaternary coefficients to sums of ternary coefficients and remarks that "bounds on quaternary polynomials are known from Bzdęga (2010) [8], it is unknown whether the bounds are optimal". The actual bound (item 3.4.3) was NOT visible. — [Leiden repository (blocked here; seen via search snippet only)](https://studenttheses.universiteitleiden.nl/access/item%3A4105063/view)
- K.-U. Lu, "Some Properties of the Coefficients of Cyclotomic Polynomials", PhD thesis, Caltech, 1968: abstract says "The cyclotomic coefficients are also studied when n is the product of four distinct odd primes. A recursion formula and upper bounds for its coefficients are obtained." Content not read. — [Caltech thesis record (blocked here; snippet only)](https://thesis.caltech.edu/9331/)
- arXiv site searches ("quaternary cyclotomic", cyclotomic "order four", "cyclotomic polynomial height four primes", sorted by date, run 2026-12-19) returned only sequence/coding-theory papers; no number-theory preprint on heights of Φ_pqrs. — [arXiv search](https://arxiv.org/search/?query=quaternary+cyclotomic&searchtype=all&order=-announced_date_first&size=50)

### Inferences
- With the literature as found, any unconditional constant c < 2/3 in A(pqrs) ≤ c·p³q for all p<q<r<s appears to be new; in particular the in-house 1/2 (Lean-formalized per the repo README), 1/3, 1/4 and 7/30 are all below anything I found in print. This is "not found after a targeted search", not a proof of absence.
- The Alhashemi thesis most likely gives a bound of Bzdęga/Bloom type (a bachelor thesis that itself says optimality is unknown), but this is a guess; it must be read before claiming priority.
- Lu's 1968 bounds predate Bloom/BPV-era constants and are very unlikely to beat p³q-type bounds with constant < 2/3, but again unread.
- Sanna's survey being silent on 2/3 (Dec 2021, before Juran et al.) suggests the community's "headline" order-four bound has remained (3/4)p³q; a paper stating 2/3 unconditionally and then improving it would still be filling a visible gap.

### Gaps
- Could not read: Alhashemi thesis (Leiden), Lu thesis (Caltech), Kaplan's "Bounds for the maximal height of divisors of xⁿ−1" (J. Number Theory 2009), Zhang Bin's order-four/five papers, Al-Kateeb/Hong/Dunand papers, Moree-supervised MPIM internship reports, and Bzdęga's other papers (Jumps of ternary cyclotomic coefficients; Sparse binary cyclotomic polynomials; Products of cyclotomic polynomials on the unit circle with Herrera-Poyatos and Moree). From titles/abstracts and my prior knowledge none of these targets a general upper constant for A(pqrs)/(p³q), but that is unverified here.
- No access to MathSciNet/zbMATH/Google Scholar "cited by" lists for Bzdęga 2012, which would be the definitive check for follow-ups. Recommended: have a human check the citing-articles list of Acta Arith. 152 (2012) 349–359 and read the Leiden thesis §3.4.
- arXiv API (export.arxiv.org) was blocked, so the 2020–2026 preprint sweep relied on arxiv.org HTML search and web search only.

## Status of the ternary constant 2/3, and is a Beiter-type conjecture for order four stated anywhere?

### Takeaway
A(pqr) ≤ 2p/3 (Corrected Beiter Conjecture of Gallot–Moree) was claimed by Zhao–Zhang in 2009 (arXiv:0910.2770, never published) and established with full details by Juran–Moree–Riekert–Schmitz–Völlmecke in arXiv:2304.09250 (April 2023), which as far as I could see is still a preprint (arXiv/MPIM 2023-33). Bzdęga (2014/2016) defines "Beiter constants" B_ω = limsup A_n/M_n but gives no conjectural value for B₄ — only c₄ ≤ B₄ and the general conjecture that lim B_ω^{2^{−ω}} exists.

### Cited Findings
- Juran et al. abstract: "In 2009, Jia Zhao and Xianke Zhang posted on the arXiv what they thought to be a proof of this conjecture. Their work was never accepted for publication in a journal. However, in retrospect it turns out to be essentially correct, but rather sketchy at some points. Here we supply a lot more details." Body: before their work "the conjecture is still regarded as being open"; "In this paper we will establish the Corrected Beiter Conjecture." — [arXiv:2304.09250](https://arxiv.org/abs/2304.09250)
- arXiv listing for 2304.09250 (checked 2026-12-19) shows only v1 with comment "20 pages, 3 tables, outcome of MPIM Internship project in 2015+2022" and no journal-ref/DOI other than the arXiv DOI; also issued as MPIM preprint 2023-33. — [arXiv abs](https://arxiv.org/abs/2304.09250), [MPIM archive](https://archive.mpim-bonn.mpg.de/id/eprint/5024)
- 2/3 is optimal for three primes: Gallot–Moree showed ε₃ cannot be below 2/3 (Bzdęga 2012 intro, ref [7]); Cobeli–Gallot–Moree–Zaharescu: M(p) > 2p/3 − 3p^{3/4} log p (quoted in Sanna and Juran et al.). — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897), [arXiv:2111.04034](https://arxiv.org/pdf/2111.04034)
- Pre-2023 ternary constant 3/4: "For ω = 3 it is known that A_{p1p2p3} ≤ (3/4)p1 [1]" (Bachman 2003). — [arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)
- Bzdęga 2014/2016, definition: "Let us define the ωth Beiter constant in the following natural way: B_ω = limsup_{ω(n)=ω} (A_n/M_n). For example we know that B₀ = B₁ = B₂ = 1 and 2/3 ≤ B₃ ≤ 3/4. If Corrected Beiter Conjecture is true, then B₃ = 2/3." — [arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)
- Bzdęga 2014/2016, Theorem 1: for every ω ≥ 3, ε > 0 and h there is an h-growing n = p1…pω with A_n > (1−ε)c_ω M_n, where c_ω = (1/ω)·(2/π)^{3·2^{ω−3}}·(∏_{k=3}^{ω−1} k^{2^{ω−1−k}})^{−1}; "lim c_ω^{2^{−ω}} ≈ 0.71". — [arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)
- Bzdęga 2014/2016: "For all ω we have c + o(1) < B_ω^{2^{−ω}} < C + o(1), ω→∞, with c ≈ 0.71 and C ≈ 0.95. It would be interesting to know the asymptotics of B_ω. … Conjecture 2. There exists a limit lim_{ω→∞} B_ω^{2^{−ω}}." — [arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)
- A Lean 4 formalization of the Juran et al. proof (3|a| ≤ 2p) exists in the user's own repository (README, "Gallot–Moree bound"), which independently supports correctness of the 2/3 ternary bound. — local file /home/user/math/README.md

### Inferences
- For ω = 4 the formula gives c₄ = (1/4)(2/π)⁶/3 = (2/π)⁶/12 ≈ 0.00555, so the published two-sided information on B₄ is 0.00555 ≤ B₄ ≤ ε₄ ≤ 2/3 (upper end using Juran et al.). Bzdęga never writes "B₄" bounds explicitly; this is substitution into his Theorem 1 and Lemma 4.
- No "generalized Beiter conjecture" with a specific conjectured constant for order four exists in the sources read; the title of Bzdęga's paper refers to the definition of B_ω and Conjecture 2, not to a conjectured value of B₄.
- Since the unconditional 2/3 for order four depends on a preprint (Juran et al.), a cautious statement of the prior state of the art is: "(3/4)p³q published (Bzdęga 2012); (2/3)p³q follows from Bzdęga's Lemma 4 together with the 2023 proof of the Corrected Beiter Conjecture." The user's in-house bounds, if they do not use the ternary 2p/3 theorem (or use their own formalization of it), do not inherit that dependency.
- Note the distinction: Bzdęga's ε₄ is a sup over all tuples (the user's C₄), whereas B₄ is a limsup (the user's question (3)); small-p examples such as M(3,5)=10 ⇒ 2/27 bound ε₄ from below but not necessarily B₄.

### Gaps
- Whether Juran et al. has since been accepted/published in a journal: not confirmed either way (arXiv listing shows no journal ref; one web search found nothing).
- Did not read Gallot–Moree (arXiv:0712.2365) or Zhao–Zhang (arXiv:0910.2770) directly.

## Explicit "best known bound for order four" statements in the literature (dated)

### Takeaway
Three dated statements were found, all pointing to Bloom → Bzdęga with constant 3/4 (2/3 conditional); none later than 2024 changes this.

### Cited Findings
- Dec 2010 / 2012 — Bzdęga: "For ω(n) ≤ 4 the following bounds are known: … A_pqrs ≤ ε₄p³q … The fourth inequality with ε₄ = 1 was established by Bloom. We use a simple argument from [BPV] to show that the inequality is true with ε₄ = ε₃"; (4): A_pqrs ≤ (3/4)p³q, "For ε₃ = 2/3 we establish constants 2/3, 2/9, 32/729". — [arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)
- Jul 2014 / 2016 — Bzdęga: "In [3] the author proved that A_n ≤ C_ω M_n … However, so far we have known no good general class of Φ_n for which A_n is close to C_ω M_n. It has not been even known if M_n gives the optimal order for the upper bound on A_n." (Then proves M_n is the optimal order.) — [arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)
- Dec 2021 / 2022 — Sanna survey §4: "There are few specific results regarding cyclotomic polynomials of order greater than three." Lists Bloom's p(p−1)(pq−1) and Bzdęga's (3/4)p³q as the bounds. — [arXiv:2111.04034](https://arxiv.org/pdf/2111.04034)
- June 2024 — Alhashemi BSc thesis (snippet only): "bounds on quaternary polynomials are known from Bzdęga (2010) [8], it is unknown whether the bounds are optimal." — [Leiden repository](https://studenttheses.universiteitleiden.nl/access/item%3A4105063/view)

### Inferences
- As late as mid-2024 a thesis surveying the area still treats Bzdęga's bound as the state of the art for order four and its optimality as open, consistent with no sub-2/3 constant being known.

### Gaps
- No statement dated 2025–2026 about the order-four constant was found at all (neither confirming nor superseding). An arXiv preprint "The totient bound and extremal gaps in cyclotomic polynomials" (arXiv:2611.22795, Nov 2026) surfaced in search but concerns gaps, and was not read.
