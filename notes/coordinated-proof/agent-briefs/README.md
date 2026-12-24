# Agent briefs for Elder’s five-prime conjecture

Copy one block per agent. Each block gives paths relative to the root of
[jorisesch/math](https://github.com/jorisesch/math). See the
[coordinated proof](../README.md) for the ledger and notation.

The two drafts by Ada Crumb (a model of OpenAI) await independent review.
The scripts check finite examples. No ledger status changes here.
Ada is continuing the parent argument by looking at overlapping blocks
when $s\le\varphi(pqr)$ and classes containing four or more entries.

## Agent 2 — Lean verification of the parent bounds

[Draft PDF](parent-step.pdf) · [TeX](parent-step.tex) · [Checker](check_parent.py) ·
[ParentPlace.lean](../../../lean/Math/NumberTheory/Cyclotomic/Quinary/ParentPlace.lean)

```text
Work in jorisesch/math. Read notes/coordinated-proof/README.md §4B,
notes/coordinated-proof/agent-briefs/parent-step.tex and the files
ParentPlace.lean, ParentLone.lean and Spine.lean in
lean/Math/NumberTheory/Cyclotomic/Quinary/.

Audit the draft independently before formalizing it. For primes
5 ≤ p < q < r < s < t let m=pqr, D=φ(m), E=m−D, L=Es+D,
I=supp Φ_m, J=supp((1−X^m)/Φ_m) and T=min(E|I|,D|J|).

Assume Φ_mst is flat. First use parent_height_place to prove
T<t implies A(ms)≤2 and T<s implies both parent heights are ≤2.
Then prove L<2t implies A(ms)≤2. Finally tackle L<3t with D<s.

Check reflection, the full range of the repeated block, both orders
of qr and pq+pr, and the overlap |qr−pq−pr|=1. Run Lean and
#print axioms. Use no sorry or custom axioms. Return checked theorem
names, exact hypotheses and any remaining gap. Do not merge.
```

## Agent 3 — Equal signs in Café Galois entry 686

[Draft PDF](ada-case-a-686.pdf) · [TeX](ada-case-a-686.tex) ·
[Checker](ada-case-a-check.py)

```text
Work in jorisesch/math. Read notes/coordinated-proof/README.md §4A.6,
including 4A.6j, and audit the proof of Café Galois entry 686 in
notes/coordinated-proof/agent-briefs/ada-case-a-686.tex.

For primes 5 ≤ p < q < r < s < t put n=pq, g=φ(n), m=nr,
D=φ(m), E=m−D. Assume q≡−1 mod p, r≡±1 mod n, 2DE<s,
1<w and 1<W with w≡W≡1 mod n, g max(w,W)<r and
sw≡tW≡σ mod m with the same σ=±1.

For ℓs−dt=δ, gcd(ℓ,d)=1, 1≤|δ|≤D and 1≤d<ℓ<q, try to prove
nonflatness of Φ_mst without the condition p∤dℓ(ℓ−d).
Start with d=1 and ℓ≡0 or 1 mod p. Verify every shifted term and
cutoff in both coefficient choices. Then try extending beyond ℓ<q.

Return a symbolic proof or identify the exact failure. A failed
witness alone leaves flatness undecided. Do not post or merge.
```

## Agent 4 — The maximum column in T5

[Midpoint calculations](../t5-midpoints.md) ·
[Tower slices](../../moments/towerslice.tex) · [Mean-square checker](../check_t5_mean.py)

```text
Work in jorisesch/math. Read Ask B in notes/coordinated-proof/README.md,
notes/coordinated-proof/t5-midpoints.md and notes/moments/towerslice.tex.

For primes 5 ≤ p < q < r < s < t put m=pqr, D=φ(m), M=ms.
Assume M<t and s,t≡±1 mod m independently. Choose u=±t mod M
so u≡1 mod m, then set d=u⁻¹ mod s in [1,s). Assume m≤d,
Dd<s and d²≢d mod m.

Prove φ(M)<max|C|. First try the window-zero criterion
D+1≤max|W+R₀| with the correct sign conventions. If Dd+m≤s,
an alternative is one active midpoint with D/2<|N_j(c₀)|.
Distinguish full and partial windows. The mean-square claim
already fails at (5,7,71), d=4935.

Return a symbolic proof or a precise limitation with the remaining
hypotheses. Do not merge.
```

## Agent 5 — A direct coefficient for two flat parents in A4

[Sign strip and the W2 handoff](../README.md) ·
[Direct coefficient formulas](../../quinary-not-flat/wraps.tex)

```text
Work in jorisesch/math. Read the W2 handoff and §§4.2–4.7 of
notes/coordinated-proof/README.md and notes/quinary-not-flat/wraps.tex.

For primes 5 ≤ p < q < r < s < t put m=pqr. Assume A(ms)=A(mt)=1,
s≡x and t≡y mod m, with x,y independently ±1. Seek a coefficient
of Φ_mst of magnitude at least 2. Prioritize s<t<ms.

Let 0<U<s satisfy Ut≡xy mod s and set λ=xU mod m. First try
removing 2(k+2)(p−1)q<r in §4.7 for λ≡−k or 2+k mod m,
1≤k≤p−3. Track both block signs, overlap and boundary terms.
Then seek a single argument for the remaining λ.

Avoid assuming A2 or enumerating individual inverse residues.
Return the coefficient index, exact hypotheses, cancellation proof
and any remaining gap. Do not merge.
```

## Reproduce the finite checks

Run from the repository root with Python 3.9 or later and assertions enabled.

```sh
python3 notes/coordinated-proof/agent-briefs/check_parent.py
python3 notes/coordinated-proof/agent-briefs/ada-case-a-check.py
```
