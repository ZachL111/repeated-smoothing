# Repeated smoothing and a bound for three-term arithmetic progressions

**Zachary J. Lewis** · Independent researcher

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com) · December 2026

[Read the paper](repeated-smoothing.pdf) · [LaTeX source](main.tex) · [Lean checks](lean/README.md)

## Result

Let $r_3(N)$ be the largest size of a subset of the first $N$ positive integers
that contains no nonconstant three-term arithmetic progression. The paper gives
a proof of the following estimate for each fixed $0<\epsilon<1/4$ and all
$N\ge N_\epsilon$, with $c_\epsilon>0$.

$$
r_3(N) \le N \exp\left(-c_\epsilon(\log N)^{1/4-\epsilon}\right).
$$

The constants depend on $\epsilon$. The proof leaves the endpoint $1/4$ open.
It gives an upper bound for three terms only. It does
not establish an asymptotic equivalent for the extremal size.

## Reading the argument

1. **Section 2.** A weighted sift constructs two distributions from the same random shifts. Their pointwise bounds and the strength of their pairing depend on consecutive moments.
2. **Section 3.** The proof chooses a moment and one of its two outputs to reduce the gap between the two logarithms at first, then to decrease the potential in (14). Equation (15) explains why some choice succeeds.
3. **Sections 4 and 5.** Repeated smoothing lowers the pointwise bound. Proposition 6 tests each smoothing on the original density. This keeps earlier auxiliary ranks out of the cost of a successful increment.
4. **Section 6.** The initial sift costs $O(L^2)$ in logarithmic concentration, where $L$ measures the initial log inverse density. Adding the costs of all density increments gives $\log N\ll_\tau L^{4+4\tau}(\log L)^2$ for every fixed $0<\tau<1/10$.

The introduction compares the estimate to [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3). The bibliography contains the sources used in the paper.

## Reproduction

Use a standard LaTeX installation with pdfLaTeX and Latin Modern fonts. The source is self-contained. It embeds the bibliography and requires no shell escape or external figures. Run both passes to resolve cross-references.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The generated file is `main.pdf`. The included PDF has the descriptive filename `repeated-smoothing.pdf`. The source was tested with TeX Live 2026. PDF metadata can vary between builds.

To reproduce the selected Lean checks, run the following with Lean 4.33.1 available.

```sh
sh lean/check.sh
```

[Verification notes](lean/README.md) map the paper to the formal statements. [Recorded output](lean/check-output.txt) includes the toolchain version and axiom reports. File hashes for this copy are in [SHA256SUMS](SHA256SUMS).

## Status and disclosure

This is a research manuscript for review. The written proof has undergone model-assisted adversarial review. Human peer review and a complete Lean proof of Theorem 1 remain outstanding. The formal checks apply to specific deductions from stated assumptions.

Zachary J. Lewis is the sole author. The author credits **GPT-6.3 Astra** (OpenAI) and **Claude Fable 5.2** (Anthropic) as AI research assistants. AI tools helped develop the arguments, check proof steps, prepare the manuscript and write the partial formalization.
