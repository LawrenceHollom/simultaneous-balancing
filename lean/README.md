# Probabilistic Komlós–Steinitz

The main theorem is `KomlosSteinitz.probabilistic_komlos_steinitz` in
`KomlosSteinitz.lean`. For vectors $v_i$ in the Euclidean unit ball of
$\mathbb R^d$, $d\ge1$, let $S_k=\sum_{i\le k}\varepsilon_i v_i$
with independent uniform signs and let $\tau=\sum_i\|v_i\|_2^2$.
There are absolute positive constants $c_0,C$ such that for all
$R,L\ge c_0$,

$$
\Pr\left(\|S_n\|_\infty\le R,\ \max_{0\le k\le n}\|S_k\|_2\le L\sqrt d\right)
\ge \exp\left(-\frac{C\tau}{\min(R^2,L^2)}\right).
$$

`probability_eq_count` expresses the probability as the number of good
sign words divided by $2^n$. `path_iff_prefix_sums` identifies the
recursive path condition with the bounds on the original ordered prefixes.

`Simultaneous.lean` adds terminal coordinate constraints to the filtered
signing construction from the [Euclidean Steinitz–Bergström formalization](OAI/README.md).
`Blocking.lean` and `Main.lean` turn simultaneous deterministic signing
into the probability bound by partitioning into low-energy blocks and
averaging over independent internal and whole-block signs.

## Build and audit

The project pins Lean 4.33.0 and a matching Mathlib revision.

```sh
lake exe cache get
lake build
lake env lean KomlosSteinitz.lean
```

The axiom audit at the end of `KomlosSteinitz.lean` reports
`propext`, `Classical.choice`, and `Quot.sound`.
