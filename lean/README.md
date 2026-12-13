# What Lean checks

The four files use Lean 4.33.1 and import only Init. Run `sh lean/check.sh` from the directory containing `main.tex`. The script switches to the directory with the pinned toolchain. To use a specific binary, set the environment variable `LEAN` to its absolute path. Each file is independent.

The checked statements concern an abstract linearly ordered commutative ring. All analytic bounds, finite probability spaces and their links to the hypotheses must be justified by the [written proof](../repeated-smoothing.pdf). These checks do not amount to a formalization of Theorem 1.

## Scope of the formalization

* **Sift.lean** proves the simultaneous selection from the three normalized expectations of Lemma 3. Use the positive support of the tilted shift law as T and the positive conditional support of the pair as A(t). The two mass tests u,v are $M_p e^{-pa}/u_1$ and $M_p e^{-pu}/u_2$, where the u in the second exponential denotes the manuscript's log cap. Set $x=J M_{p-1}/M_p$ and $y=1/x$ on conditional pairs. Their positivity follows from the tilt $J^p$ for $p\ge1$. The formal proof uses the tangent inequality $16x+1/x\ge8$ to combine the Markov and reciprocal steps. Average is a structure passed as an argument, whose fields specify evaluation of constants, addition, scaling and order preservation. Calculation of the three expected values from the measures is a mathematical input.
* **Budget.lean** checks the change to $\beta/D^2$, the two log gap bounds (13), and the sum of budgets in (7) using $U=\log H$, $c=\log4$, $\Delta=\Delta_p$, $A=A_p$. The actual sum upper bound obtained uses $p(t+w)$, even slightly smaller than $p(t+2w)$. The coarse choice uses ct equal to $\xi t$. The weak-shell result uses $D=\log D_{\mathrm{paper}}$, $dv=d_i b$, $z=\zeta$, and loss $2\Delta_p+\log16$. Here the decrement in scale is a single copy of D and $v_X\le b$ follows from the cap of h. Its last expression is $d_{i+1}b$.
* **MomentChoice.lean** checks the discrete choice leading to (14), conditional on the displayed inequalities. Take $n=P,\ h=h_0,\ k=1-2G,\ H_i=H_i^{\rm paper},\ s_i=\psi_u(H_i),\ A_i=I_u(H_i)$. Functions a,x,y,l,r,w at i refer to moment $p=i+1$, with values $a_X/a,t_X/t,t_Y/t,R_u(m_X/m),R_u(m_Y/m),R_u(H_p)$, respectively. The assumptions in hg follow from positivity, the cap bound, convexity and monotonicity of $R_u$, the definitions of $\psi_u,R_u$, and (13). The assumption hder follows for increasing endpoints from monotonicity of $\psi_u$ and its integral.

The formal proof uses the two cases for the step length in Section 3. Put $z=e=\sqrt{h_0}$ in rectangle_step. On an increasing step of length d on which both choices fail, the cost h is at most the right rectangle $s_{i+1}d$. If $d\le z$, this is at most $A_{i+1}-A_i+z(s_{i+1}-s_i)$. If $d>z$, the cost is bounded by $e d$ directly. The formalized prefix estimate thus uses only monotonicity and gives total error at most $\sqrt{h_0}(\psi_u(K)+K)$. This tends to zero uniformly in the parameters under the manuscript's threshold choices. In particular hcost holds by the same positive integral margin in the manuscript, proving existence of one i and the corresponding side of (14).

## The last iteration

**Iteration.lean** proves `P11.density_iteration`. A state can include the current set and its Bohr host. Use the following dictionary for the end of Section 6.

| Lean parameter | Meaning in the paper |
|---|---|
| `remaining` | Log inverse relative density |
| `rank`, `loss` | Rank and log inverse radius of the current host |
| `L`, `c` | Initial upper budget and positive lower bound on a log gain |
| `D` | Initial rank, equal to one |
| `U` | Uniform rank cost per unit of log gain from (28) |
| `V` | Uniform upper bound on log radius loss per increment from (28) |
| `n` | Integer with $nc>L$ |
| `N` | $\log M$, where $M=2N_{\rm paper}+1$ |
| `A` | $\log 4+2\log(1/\alpha_0)$ |
| `H` | Upper bound for $\log(8(4d/c_{\rm paper})^2)$ over admissible ranks |

The hypothesis `step` only requires the local alternative for ranks at most $D+UL$. This makes it possible to choose fixed bounds for $V$ and $H$. The conclusion supplies a state satisfying the terminal inequality with rank at most $D+UL$ and loss at most $nV$. In particular it yields the global estimate

$$
\mathtt{N}\le A+2(D+UL)(H+nV).
$$

No Lean file proves the local increment alternative, the Fourier and Bohr estimates or the limiting argument. The script reports the axiom dependencies of nine named declarations using Lean's `#print axioms`. In the recorded run these are `propext`, `Classical.choice` and `Quot.sound`.
