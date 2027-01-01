# Checks for the preprint

[verify.py](verify.py) is the computer part of the proof. It uses exact integer and
rational arithmetic, takes about five seconds, and needs `python-flint`.
[check_counts.py](check_counts.py) makes further tests that the proof does not need,
with the standard library only.

```sh
python3 -B verify.py
python3 -B check_counts.py
```

Run both without the option `-O`, which would switch the assertions off.

## Data files

Every polynomial in one variable is a list of coefficients, constant term first.
The index `e` = 0, 1, 2 stands for $u_1^2$, $u_1u_2$, $u_2^2$.

| File | Contents |
| --- | --- |
| [derivatives.json](derivatives.json) | The matrices $N_v(k)$ for `t`, `x`, `y`. Each entry is a list of `[[i, a, b], polynomial in k]` for $t^ix^ay^b$. |
| [cert_even.json](cert_even.json), [cert_odd.json](cert_odd.json) | `masters` lists the nine polynomials as `[T, a, b, e]`. `cert` has one identity for each: `D`, `S` (coefficients of the nine) and `C`, a list of `[[rule, e, T, a, b], coefficient]`. The rule is `t`, `x`, `y` or `s` (symmetry). |
| [cert_obs.json](cert_obs.json) | The identity for the last term of the formula for $a(2m-1)$. |
| [relations.json](relations.json) | The matrix $B(m)$: the seven free coordinates, the thirteen others, and their coefficients as numerator and denominator. |
| [recurrences.json](recurrences.json) | The two recurrences. Entry $i$ is the coefficient of $a(n+i)$. The order-13 one is multiplied by 16. |
