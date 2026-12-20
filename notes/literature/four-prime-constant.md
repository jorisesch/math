# Four-prime cyclotomic heights in the literature and in this repository

Literature search of 19 December 2026. The comparison below distinguishes the sources reviewed
from the formal proofs and separate computations in the [companion paper](../lean-proven-bounds/lean-proven-bounds.pdf).

**Scope.** We found no upper constant below 2/3 for A(pqrs)/(p³q) in the published sources reviewed. We also found no earlier evaluation of M(3,5) or M(3,7) there. Three caveats limit the verdict: the 2024 Leiden BSc thesis of Alhashemi, which has a section on quaternary bounds, remains unread behind a captcha; no citation index (MathSciNet, zbMATH, Google Scholar) was checked for papers citing Bzdęga 2012; and several older sources (Bloom, Bateman–Pomerance–Vaughan, Kaplan 2010) are cited second-hand.

## Upper bounds in the sources reviewed

Bzdęga's 2012 constant ε₄ is defined as the smallest constant valid for all prime tuples, so it is exactly C₄ ([arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)). His four-prime bound is not a numbered theorem. It is display (4) of the introduction, proved as Lemma 4, "ε₄ ≤ ε₃", by the chain A(pqrs) ≤ A(pqr)·S(pq)·S(p)·S(1) ≤ ε₃p · pq/2 · p · 2 = ε₃p³q, where S denotes the sum of absolute coefficients ([arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)). The same display already says "For ε₃ = 2/3 we establish constants 2/3, 2/9, 32/729", so **2/3 for four primes has been in print conditionally since 2010**. It became unconditional when Juran, Moree, Riekert, Schmitz and Völlmecke completed the Zhao–Zhang proof of the corrected Beiter conjecture in 2023 ([arXiv:2304.09250](https://arxiv.org/abs/2304.09250)). That paper showed only an arXiv v1 with no journal reference when checked on 19 December 2026, and no source we read restates 2/3 for four primes as an unconditional theorem.

Every later source we read leaves the constant where Bzdęga put it. Sanna's survey lists only Bloom's A(pqrs) ≤ p(p−1)(pq−1) and Bzdęga's (3/4)p³q, and says "there are few specific results regarding cyclotomic polynomials of order greater than three" ([arXiv:2111.04034](https://arxiv.org/pdf/2111.04034)). Bzdęga's 2016 paper proves a lower bound and gives no new upper bound ([arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)). His 2017 paper improves the general upper bound to B_k ≤ (C+ε_k)^{2^k} with C < 0.859125, but states no separate bound for k = 4 ([arXiv:1606.07622](https://arxiv.org/pdf/1606.07622)). We derived that its recursion gives only B₄ ≤ 1 at k = 4, as does Lemma 3 of the 2012 paper; this is our arithmetic, not a published statement. Juran et al. apply the 2p/3 bound only to ternary results, and a full-text search found no mention of four primes ([arXiv:2304.09250](https://arxiv.org/pdf/2304.09250)). Bachman wrote in February 2026 that for order k ≥ 4, "aside from explicitly calculating A(n) for specific values of n, almost nothing is known" ([arXiv:2602.07727](https://arxiv.org/abs/2602.07727)).

The two theses flagged earlier are now half resolved. Lu's 1968 Caltech thesis was read first-hand: its Theorem 7 is |c_n| ≤ p²(q−1)(r−1) ([Caltech thesis record](https://thesis.caltech.edu/9331/)). That bound depends on the third prime and is not of the form c·p³q. Since r > q ≥ p + 2 gives (q−1)(r−1) > pq, it is weaker even than Bloom's constant 1 for every tuple (our derivation), so it poses no priority threat. Alhashemi's 2024 Leiden BSc thesis is still unread, because the repository serves the PDF only after a captcha ([Leiden record](https://hdl.handle.net/1887/4105062)). A search snippet shows a section 3.4 "Bounds on Quaternary Cyclotomic Polynomials", a bound numbered 3.4.3, and the sentence "bounds on quaternary polynomials are known from Bzdęga (2010), it is unknown whether the bounds are optimal". That wording suggests no claimed improvement, but this is an inference from a snippet.

## The lower bound 2/27 recurs at p = 3 and is not exceeded in our data

The explicit lower constant we found is Bzdęga’s. His 2016 Theorem 1 gives, for every ε > 0, tuples with A(n) > (1−ε)c_ω M_n, where each prime can be made arbitrarily large relative to the product of the previous ones ([arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)). Substituting ω = 4 gives **c₄ = (2/π)⁶/12 = 16/(3π⁶) ≈ 0.00555**; Bzdęga does not write this number out. The paper's contribution is the order p³q, not the constant: before it, "it has not been even known if M_n gives the optimal order" ([arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)). We found no published table of quaternary heights by (p, q) and no published value of M(p,q) = max over r, s of A(pqrs). OEIS and the Arnold–Monagan data were unreachable, so a table there cannot be excluded.

The 2/27 bound rests on this repository's own results: Lean proofs of M(3,5) = 10 and M(3,7) = 14. We confirmed the maximisers with a separate direct program, itself cross-checked against exact polynomial division. The table shows the original scan, before the larger witnesses in Appendix B.

| Tuple p·q·r·s | A(n) | A/(p³q) | Status |
|---|---|---|---|
| 3·5·71·1039 | 10 | 2/27 ≈ 0.0741 | M(3,5) = 10 proved in repo; value re-verified |
| 3·7·139·4801 | 14 | 2/27 | M(3,7) = 14 proved in repo; value re-verified |
| 3·11·109·5521 | 22 | 2/27 | search maximum; value verified directly |
| 3·13·53·443 | 25 | 0.0712 | search maximum (2q−1) |
| 3·23·47·17341 | 44 | 0.0709 | search maximum (2q−2) |
| 5·7·59·2129 | 43 | 0.0491 | plateau for r ≤ 251 |
| 7·11·47·10691 | 104 | 0.0276 | search maximum |
| 11·13·37·449 | 429 | 0.0248 | search maximum |
| 17·19·53·89 | 1732 | 0.0186 | search maximum |

Appendix B now records coefficients of magnitudes 22, 26, 34 and 38 at p = 3 and q = 11, 13, 17 and 19, and magnitude 44 at (5,7). Together with the two Lean examples, six pairs now have a witness of magnitude 2q at p = 3. The [separate integer search](../lean-proven-bounds/code/farey/results.txt) supplies the matching upper bounds for the five additional cases. For q = 23 the old search gives only a lower bound of 44.

The original scan of 76,481 quadruples with pqrs ≤ 2·10⁶ found no ratio above 2/27. Its single equality case and the larger witnesses are consistent with M(3,q) ≤ 2q. The general inequality remains open. Search depth varies with p, so the declining ratios provide little evidence about the large-p limit.

## Two limits and the uniform constant

Bzdęga's papers define three quantities. The 2012 ε₄ is a supremum over all tuples, equal to C₄ ([arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)). The 2016 "Beiter constant" is B_ω = lim sup over ω(n) = ω of A_n/M_n, with no condition on the smallest prime ([arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)). The 2017 paper redefines B_k as the lim sup as p₁ → ∞ ([arXiv:1606.07622](https://arxiv.org/pdf/1606.07622)). Here we use odd squarefree products throughout, as in the introduction of the 2016 paper.

The value of lim sup A(pqrs)/(p³q) as p → ∞ is therefore **unknown, with published window 0.0055 ≤ B₄ ≤ 2/3**. The lower end holds because Bzdęga's construction lets p₁ grow without bound. The 2016 paper states no conjectured value for B₄; its only conjecture is that lim B_ω^{2^{−ω}} exists, with that quantity known to lie between about 0.71 and 0.95 ([arXiv:1407.3359](https://arxiv.org/pdf/1407.3359)). The 2017 paper lowers the upper base to 0.859125 ([arXiv:1606.07622](https://arxiv.org/pdf/1606.07622)).

**The unrestricted limsup equals C₄.** Fix m = pqr and s > r prime. Write an index of a largest absolute coefficient as js + c with 0 ≤ c < s. For any larger prime S ≡ s mod m, Appendix B.4 gives a_{mS}(jS+c) = a_{ms}(js+c). The two sums end at j, and the residues (j−i)S+c and (j−i)s+c agree modulo m. Dirichlet’s theorem supplies arbitrarily large S. Hence A(mS) ≥ A(ms) with the same denominator p³q. Taking the supremum over the original tuples gives B₄(2016) ≥ C₄, and the reverse is immediate. This also covers s ≤ m, where periodicity for primes above m alone would not suffice.

Consequently 2/27 ≤ B₄(2016) = C₄ ≤ 7/30. For the 2017 convention, c₄ ≤ B₄(2017) ≤ C₄. The argument keeps p fixed and leaves open whether the latter inequality is strict.

## Where the reviewed upper bounds lose cancellation

The published upper bounds are one technique with successively better inputs. Bloom's bound, the Bateman–Pomerance–Vaughan recursion and Bzdęga's Lemma 4 all bound a signed sum of about p²q terms by the triangle inequality ([arXiv:1012.3897](https://arxiv.org/pdf/1012.3897)). Bloom's formula and the Bateman–Pomerance–Vaughan step are known here only through Sanna and Bzdęga, since neither original was read. Bzdęga's finer tools start working only at five primes. His 2012 Lemma 2 does use a CRT-type signed count with Sperner's theorem, and his 2017 paper uses a CRT parametrisation on the unit circle ([arXiv:1606.07622](https://arxiv.org/pdf/1606.07622)).

The ternary toolkit has not crossed to four primes. Kaplan's lemma is a ternary identity, and Sanna lists about eleven papers using it, all ternary ([arXiv:2111.04034](https://arxiv.org/abs/2111.04034)). What Kaplan carried to order four is periodicity in the largest prime, which with one computed value gives the flat family Φ_{3·5·31·s}. Elder built the only general order-four coefficient machinery in print, and he writes that "we only have tools to investigate the case where s ≡ ±1 (mod pqr)" ([arXiv:1207.5811](https://arxiv.org/abs/1207.5811)). The complementary-sum trick has a direct published precedent in the Zhao–Zhang identity Σ a_pq(m)χ_k(m) = 0, used in the 2p/3 proof, and that use is ternary only ([arXiv:2304.09250](https://arxiv.org/abs/2304.09250)). Liu's jump-one generalisation gives height at most 2 for a truncated product at four primes, which is not Φ_pqrs ([arXiv:1209.6026](https://arxiv.org/abs/1209.6026)).

Against that background, several of the methods used here have no published four-prime precedent that we found. These are the two-free-prime coefficient formula with Farey-cell reduction behind M(3,5) and M(3,7), the use of the ternary diameter bound to reach 1/2, and the view of Φ_pqr as a three-dimensional CRT array whose line differences telescope. Section 5 of the companion paper includes the proofs through 7/30. See also the [standalone proof](../seven-thirty/seven-thirty.pdf).

No source states a barrier theorem. The literature says only that almost nothing is known beyond explicit computation, and that the order p³q itself was settled in 2016. The specific obstacles are our inferences. Upper bounds lose by ignoring cancellation among roughly p²q signed terms. Lower bounds go through the maximum of |Φ_n| on the unit circle, a route that loses a factor of about 8 already for three primes (c₃ ≈ 0.086 against 2/3). We also derived B₄^Σ ≤ 1/6 from the 2017 recursion, which caps that route at 1/6 for four primes. A ternary-style case analysis does not transfer either, because the four-prime coefficient formula has a term count that grows with p and q.

## Conclusion

The repository gives the uniform interval [2/27, 7/30]. The lower endpoint follows from a single example. The upper endpoint uses Lean with compiled checks. These results improve the comparison with the sources reviewed, subject to the gaps in coverage above.

Two checks should precede any priority claim: read section 3.4 of the Alhashemi thesis, and scan the citing-articles list for Bzdęga's Acta Arithmetica 152 (2012) paper in MathSciNet or zbMATH. The sharpest open question the data raise is whether C₄ = 2/27, which would follow from M(3,q) ≤ 2q together with a bound below 2/27 for all p ≥ 5. The asymptotic constant is a separate problem, and current numerics cannot separate candidate values for it.
