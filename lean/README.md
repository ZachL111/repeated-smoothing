# Lean checks for the repeated smoothing manuscript

[Paper](../repeated-smoothing.pdf) · [LaTeX](../main.tex) · [Complete check output](check-output.txt)

These four independent files check specific deductions from hypotheses. They import only `Init`. The proof of Theorem 1 still depends on the mathematical arguments in the paper.

## Reproduce the run

Use the pinned Lean 4.33.1 toolchain. From the directory containing `main.tex`, run

```sh
sh lean/check.sh
```

The script changes into the directory with `lean-toolchain`, prints the version, screens the four sources for placeholders, checks each file with one worker, and inspects the axiom reports. To specify an installed binary set `LEAN` to its full path. All eleven theorem declarations are checked. Nine have explicit `#print axioms` commands. The two supporting declarations in `Sift.lean` are dependencies of `select_sift`.

The four filenames below agree with the paper. Names in backticks are Lean identifiers. The exact statements at the end of each section include every hypothesis and the conclusion.

## Common setting

All declarations use the namespace `P11`. Scalar variables belong to a type `R` with these Lean instances.

```lean
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
```

Thus the deductions work over a linearly ordered commutative ring. In `MomentChoice.lean` and `Iteration.lean`, natural numbers use the local instance `Semiring.natCast`. Scalar inequalities involving logs, norms or integrals are supplied as hypotheses after the paper evaluates or bounds those quantities.

## [Sift.lean](Sift.lean)

**Lemma 3, equations (7) and (8).** The result is a simultaneous selection from three normalized expectation bounds. An `Average` is a functional that evaluates constants correctly, is additive and respects scalar multiplication and pointwise order.

* `reciprocal_tangent` assumes $y\ge0$ and $xy=1$. It gives $8\le16x+y$.
* `average_tangent` assumes the four averaging laws, pointwise $y\ge0$ and $xy=1$. It gives the same inequality after averaging.
* `select_sift` takes one average over $t$ and an average on each fibre over $t$. The two mass tests $u,v$ are nonnegative. In each fibre $y\ge0$ and $xy=1$. The averages of $u,v$ and of the fibre mean of $y$ are each at most one. It produces the same $t$ for both bounds $u(t),v(t)\le4$ and the lower bound $1/4$ on the fibre mean of $x$.

In the paper use the positive supports under the tilt. The mass tests are $M_p e^{-pa}/u_1$ and $M_p e^{-pa_h}/u_2$. Use $x=\mathcal J M_{p-1}/M_p$ and $y=1/x$ on a pair drawn conditionally on the shifts. The identities for the tilted law and the expectation bounds are mathematical inputs.

<details>
<summary>Exact Lean hypotheses and conclusions</summary>

```lean
structure Average (α R : Type) [CommRing R] [LE R] where
  ev : (α → R) → R
  constant : ∀ c, ev (fun _ => c) = c
  add : ∀ f g, ev (fun a => f a + g a) = ev f + ev g
  scale : ∀ c f, ev (fun a => c * f a) = c * ev f
  mono : ∀ {f g}, (∀ a, f a ≤ g a) → ev f ≤ ev g

theorem reciprocal_tangent {x y : R} (hy : 0 ≤ y) (hxy : x*y = 1) :
    8 ≤ 16*x+y

theorem average_tangent {α : Type} (P : Average α R)
    (x y : α → R) (hy : ∀ a, 0 ≤ y a) (hxy : ∀ a, x a * y a = 1) :
    8 ≤ 16*P.ev x+P.ev y

theorem select_sift {T : Type} {A : T → Type}
    (P : Average T R) (Q : ∀ t : T, Average (A t) R)
    (u v : T → R) (x y : ∀ t : T, A t → R)
    (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t)
    (hy : ∀ t a, 0 ≤ y t a) (hxy : ∀ t a, x t a * y t a = 1)
    (eu : P.ev u ≤ 1) (ev : P.ev v ≤ 1)
    (ey : P.ev (fun t => (Q t).ev (y t)) ≤ 1) :
    ∃ t, u t ≤ 4 ∧ v t ≤ 4 ∧ 1 ≤ 4*(Q t).ev (x t)
```

</details>

## [Budget.lean](Budget.lean)

**Equations (7), (12), (13) and (25).** All three declarations concern algebra after taking logarithms.

* `switch_budget` assumes $w\ge2c$, $p\ge0$, the lower shell estimate and the pairing inequality shown below. With $U=\log H$, $c=\log 4$, $A=A_p$, $\Delta=\Delta_p$ and $d=U-b=\log D$, the first output changes scale by $D^{-2}$. The conclusions are the lower bound on its cap, the lower bound on the sum of the two log energies, the upper bound on the sum of the gaps and the estimate $m_X+m_Y\le2(c+A)+p(t+w)$. The input `vXraw` uses the original scale.
* `coarse_gap` assumes the gap budget, $2\delta\le ct$, $w\le ct$, $a_X\ge v-w$, $a=t+v$ and $ct\ge0$. Here `ct` denotes $\xi t$ and `δ` denotes $\Delta_p$. It gives the choice between a smaller gap on the $Y$ side with energy at least $v$ on the log scale and a gap at most $4\xi t$ on the $X$ side with log energy at least $v-5\xi t$.
* `weak_gap` uses the pairing with one power of $D$ in the scale change. Here the Lean variable `D` is the logarithm of the paper's $D$. Put $dv=d_i b$, $z=\zeta$ and $\mathrm{loss}=2\Delta_p+\log16$. Assume the two displayed cross and scale bounds, $v\ge0$, $w+\mathrm{loss}\le zb$, $z,b\ge0$, $v_X\le b$, $v_Y\le zb$ and $\mathrm{retained}\ge(1-z)v_X$. The conclusions bound the two log energies together, then $v_X$, then the retained log energy from below. The last lower bound is $d_{i+1}b$ after substitution.

The shell estimates, pairing, and retention hypothesis come from the written proof.

<details>
<summary>Exact Lean hypotheses and conclusions</summary>

```lean
theorem switch_budget {a v b U c w p A Δ vXraw vY : R}
    (hw : 2*c ≤ w) (hp : 0 ≤ p)
    (shell : v-w ≤ 2*b-U)
    (cross : 2*(b-Δ-c) ≤ vXraw+vY) :
    let d := U-b
    let aX := U-2*d
    let vX := vXraw-2*d
    let t := a-v
    let tX := aX-vX
    let tY := a-vY
    let mX := c+A+p*(a-b)
    let mY := c+A+p*(U-b)
    v-w ≤ aX ∧
    2*aX-2*Δ-2*c ≤ vX+vY ∧
    tX+tY ≤ t+2*Δ+2*w ∧
    mX+mY ≤ 2*(c+A)+p*(t+w)

theorem coarse_gap {v t w δ ct aX tX tY a : R}
    (h : tX+tY ≤ t+2*δ+2*w)
    (hδ : 2*δ ≤ ct) (hw : w ≤ ct)
    (hv : aX ≥ v-w) (ha : a=t+v) (hc : 0 ≤ ct) :
    (tY ≤ t-ct ∧ v ≤ a-tY) ∨
    (tX ≤ 4*ct ∧ v-5*ct ≤ aX-tX)

theorem weak_gap {dv b w D v vX vY z loss retained : R}
    (hcross : 2*dv - loss ≤ vX+vY+D)
    (hD : D ≤ b-v+w)
    (hv : 0 ≤ v) (hw : w+loss ≤ z*b) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (hc : vX ≤ b) (hY : vY ≤ z*b)
    (hretain : (1-z)*vX ≤ retained) :
    2*dv-b-z*b ≤ vX+vY ∧
    2*dv-b-2*z*b ≤ vX ∧
    2*dv-b-4*z*b ≤ retained
```

</details>

## [MomentChoice.lean](MomentChoice.lean)

**Lemma 4, equations (14) and (15).** The four declarations form the discrete part of the choice of a moment and a side.

* `rectangle_step` assumes $0\le s\le t$, $d\ge0$, $sd\le a$, $z,e\ge0$, $h\le ez$ and $h\le td$. It proves $h\le a+z(t-s)+ed$.
* `both_fail` assumes the positive mesh and weight, the bounds for $k,a,l,r$, the convexity bound, the reciprocal identity, the budget and the two failed choices written below. It gives $h\le sd$.
* `rectangle_prefix` assumes nonnegative $z,e$, the mesh bound, and the five inequalities in `hstep` at each index below $n$. It sums the one-step bound to control $nh$ by the changes in $A,s,H$.
* `moment_choice` assumes a positive mesh, $0\le k\le1$, $z,e\ge0$, the mesh bound and the strict total-cost inequality `hcost`. At each index it assumes the eight bounds and identities in `hg`. When the budget increases it also assumes monotonicity and the lower integral estimate `hder`. It gives an index $i<n$ at which $x_i\le a_i l_i$ or $y_i\le r_i$ in the notation of the code.

The correspondence to the paper is as follows. Symbols in the right column use the revised notation.

| Lean argument | Paper quantity |
|---|---|
| `i`, `n`, `h`, `k` | $p=i+1$, $n=p_{\max}$, $h=h_0$, $k=1-2G$ |
| `z`, `e` | Both are $\sqrt{h_0}$ |
| `H i`, `s i`, `A i` | $\mathcal H_i$, $\sigma_i=\psi_\varrho(\mathcal H_i)$, $I_\varrho(\mathcal H_i)$ |
| `a i`, `x i`, `y i` | $a_X/a$, $t_X/t$, $t_Y/t$ at moment $p$ |
| `l i`, `r i`, `w i` | $R_\varrho(m_X/m)$, $R_\varrho(m_Y/m)$, $R_\varrho(\mathcal H_p)$ |

The formal argument uses only inequalities for the tabulated values. Convexity of $R_\varrho$, evaluation of the integral up to $\Xi$, the strict margin and the translation back to the potential decrease are justified in the paper.

<details>
<summary>Exact Lean hypotheses and conclusions</summary>

```lean
theorem rectangle_step {h s t d a z e : R}
    (hs : 0 ≤ s) (ht : s ≤ t) (hd : 0 ≤ d)
    (ha : s * d ≤ a) (hz : 0 ≤ z) (he : 0 ≤ e)
    (hmesh : h ≤ e * z) (hbad : h ≤ t * d) :
    h ≤ a + z * (t - s) + e * d

theorem both_fail {h d s a x y l r w k : R}
    (hh : 0 < h) (hs : 0 < s)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) (ha : k ≤ a)
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (convex : 2 * w ≤ l + r)
    (inverse : s * (2 * k * w) = 1)
    (budget : (x+y)*h ≤ d) (hx : ¬x ≤ a*l) (hy : ¬y ≤ r) :
    h ≤ s * d

theorem rectangle_prefix {n : Nat} {h z e : R} {H s A : Nat → R}
    (hz : 0 ≤ z) (he : 0 ≤ e) (hmesh : h ≤ e * z)
    (hstep : ∀ i, i < n →
       0 ≤ s i ∧ s i ≤ s (i+1) ∧ 0 ≤ H (i+1) - H i ∧
       s i * (H (i+1) - H i) ≤ A (i+1) - A i ∧
       h ≤ s (i+1) * (H (i+1) - H i)) :
    (n : R) * h ≤ A n - A 0 + z * (s n - s 0) + e * (H n - H 0)

theorem moment_choice {n : Nat} {h z e k : R}
    {H s A a x y l r w : Nat → R}
    (hh : 0 < h) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (hz : 0 ≤ z) (he : 0 ≤ e) (hmesh : h ≤ e * z)
    (hcost : A n - A 0 + z * (s n - s 0) + e * (H n - H 0) < (n : R) * h)
    (hg : ∀ i, i < n →
       0 < s i ∧ 0 < s (i+1) ∧
       k ≤ a i ∧ 0 ≤ l i ∧ 0 ≤ r i ∧
       2 * w i ≤ l i + r i ∧ s (i+1) * (2*k*w i) = 1 ∧
       (x i+y i)*h ≤ H (i+1) - H i)
    (hder : ∀ i, i < n → 0 < H (i+1) - H i →
       s i ≤ s (i+1) ∧ s i * (H (i+1) - H i) ≤ A (i+1) - A i) :
    ∃ i, i < n ∧ (x i ≤ a i * l i ∨ y i ≤ r i)
```

</details>

## [Iteration.lean](Iteration.lean)

**Section 6, equation (28) and the final counting bound.** The state space `S` is arbitrary. A state can encode a set and its Bohr host. The three functions give the remaining gain budget, rank and loss of log radius.

The hypotheses of `density_iteration` are the following.

* $U,V,H\ge0$ and $L<nc$ with $n$ a natural number.
* At the initial state, the remaining budget is at most $L$, rank at most $D$ and loss at most zero. The three state quantities are nonnegative at every state.
* At any state of rank at most $D+UL$, either the displayed terminal inequality holds or some state has budget lower by at least $c$, with rank increase at most $U$ times the budget decrease and loss increase at most $V$.

The conclusion supplies a state of rank at most $D+UL$ and loss at most $nV$ satisfying the terminal inequality. It also proves the numerical bound $N\le A+2(D+UL)(H+nV)$ in the notation of the code. The exported theorem gives existence and bounds. It does not return a path.

| Lean name | Correspondence to Section 6 |
|---|---|
| `remaining`, `rank`, `loss` | Log inverse relative density, host rank, log inverse radius |
| `D`, `U`, `V` | Initial rank one, cost per unit of log gain, cost per step for log inverse radius |
| `c`, `n` | Lower bound on a log gain and an integer with $nc>L$ |
| `N` | $\log M$, with group order $M=2N_{\rm paper}+1$ |
| `A` | $\log4+2\log(1/\alpha_0)$ |
| `H` | Upper bound for $\log(8(4d/c_{\rm loc})^2)$ over ranks up to $D+UL$ |

The local alternative, uniform bounds on its costs, initial embedding, diagonal count and final limit argument are inputs or applications outside this formal statement.

<details>
<summary>Exact Lean hypotheses and conclusions</summary>

```lean
theorem density_iteration {S : Type}
    (remaining rank loss : S → R) (start : S)
    (L c U V D H A N : R) (n : Nat)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hh : 0 ≤ H)
    (hlen : L < (n : R) * c)
    (init : remaining start ≤ L ∧ rank start ≤ D ∧ loss start ≤ 0)
    (valid : ∀ s, 0 ≤ remaining s ∧ 0 ≤ rank s ∧ 0 ≤ loss s)
    (step : ∀ s, rank s ≤ D + U * L →
      N ≤ A + 2 * rank s * (H + loss s) ∨
      ∃ t, remaining t + c ≤ remaining s ∧
        rank t ≤ rank s + U * (remaining s - remaining t) ∧
        loss t ≤ loss s + V) :
    ∃ s, rank s ≤ D + U * L ∧ loss s ≤ (n : R) * V ∧
      N ≤ A + 2 * rank s * (H + loss s) ∧
      N ≤ A + 2 * (D + U * L) * (H + (n : R) * V)
```

</details>
