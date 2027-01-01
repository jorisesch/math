# Checks for the preprint

[verify.py](verify.py) is the computer part of the proof. It uses exact integer and
rational arithmetic, takes about three minutes, and needs `python-flint`. It reads
`certificates.json.gz` directly.

```sh
python3 -B verify.py
```

Run it without the option `-O`, which would switch the assertions off.

## Data files

Every polynomial in one variable is a list of coefficients, constant term first; rational
coefficients are strings such as `"-3/7"`. The index `e` = 0, …, 5 stands for
$u_0^2, u_0u_1, u_0u_2, u_1^2, u_1u_2, u_2^2$.

| File | Contents |
| --- | --- |
| [derivatives.json](derivatives.json) | $L$, the companion matrix $C$, $U_0$ and the matrices $N_v(k)$ for `t`, `x`, `y`, as lists of `[[i, a, b, e], c]` for $c\,t^ix^ay^bk^e$. |
| [certificates.json.gz](certificates.json.gz) | `zero_expressions` (3288 entries `[rule, e, T, a, b]`, rule `t`, `x`, `y` or `s` for symmetry), `masters` and `observables` as `[T, a, b, e]`, and `certificates`: 44 identities, each with `D` and `E`. A key of `E` below 3288 is a zero expression; key 3288 + m is master m, so those entries are $D\,S_m$. |
| [relations.json](relations.json) | The 20 bound and 22 free coordinates and the matrix $B(k)$, each row a denominator `D` and 22 numerators `E`. |
| [recurrence.json](recurrence.json) | Kauers's recurrence. Entry $i$ is the coefficient of $a(n+i)$, a polynomial in $n$. |
