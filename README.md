# Simultaneous Euclidean Sign-Sequence and Komlós Bounds

This repository contains the Lean proof and work-in-progress paper proving a simultaneous probabilistic form of the Komlós conjecture and the Euclidean Steinitz bound.

The headline result is:

Let $\xi_1,\ldots,\xi_n \in \{-1,1\}$ be independent and uniformly distributed
random signs. For all $c>0$, for all $C \geq C(c)>0$, and for all
$v_1,\ldots,v_n \in \mathbb{R}^d$ with $\lVert v_i\rVert_2 \leq 1$, we have

```math
\mathbb{P}\left(
\left\lVert \sum_{i=1}^n \xi_i v_i \right\rVert_\infty \leq C
\text{ and }
\max_{1 \leq k \leq n}
\left\lVert \sum_{i=1}^k \xi_i v_i \right\rVert_2
\leq C\sqrt{d}
\right)
\geq
\exp\left(-\frac{cn}{C^2}\right).
