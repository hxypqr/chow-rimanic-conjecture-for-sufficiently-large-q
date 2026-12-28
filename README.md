# Chow–Rimanić Conjecture (Function Field Lonely Runner Conjecture) for Sufficiently Large q Relative to k

**Xiyu Hu** · Lean 4 formalization

This repository proves [Conjecture 1.4 in *Lonely Runners in Function Fields*](https://arxiv.org/abs/1711.01207)
by Sam Chow and Luka Rimanić in the range $1 \le k \le c q$ for an absolute
constant $c>0$. In particular, for each fixed $k$ the result holds over
all sufficiently large finite fields. The bound on $q$ is linear in $k$.

For every finite field $F$ of order $q$, let $C_k(q)$ be the minimum
number of nonzero polynomial speeds needed so that for every Laurent
time there is a speed with fractional norm strictly below $q^{-k}$.
The speeds have no common degree bound specified in advance.
The main result is

$$
\exists c>0\;\;\forall F\;\;\forall k\in\mathbb N,\qquad
1\le k\le c q\ \Longrightarrow\ C_k(q)=Q_k=\sum_{i=0}^k q^i.
$$

## Theorems

Import [FunctionFieldLRC.LinearSecants](FunctionFieldLRC/LinearSecants.lean)
and open `FunctionFieldLRC.Quadratic.LinearRange`. The following statements
have no unproved mathematical inputs.

* [MarkClose.lean](FunctionFieldLRC/Quadratic/MarkClose.lean) proves
  `small_relations`, `function_field_linear_threshold` and
  `function_field_real_slope`. The same positive real slope works
  for every finite field and includes the endpoint.
* [LinearSharp.lean](FunctionFieldLRC/Quadratic/LinearSharp.lean) proves
  `uniform_descent`, `explicitSlope_pos`, `exact_linear_bound`,
  `exact_linear_slope` and `sharp_laurent_threshold`. For any family of
  fewer than $Q_k$ nonzero speeds, the last theorem gives a time
  $\alpha$ at which all fractional norms are at least $q^{-k}$.
  It also gives a matching cover by $Q_k$ monic speeds.
* [Time.lean](FunctionFieldLRC/Quadratic/Time.lean) uses
  $U=T^{-1}$ and $\alpha\in U F[[U]]$. The strict inequality in
  `NormCover` is equivalent to vanishing of the first $k$ positive
  coefficients. [Minimum.lean](FunctionFieldLRC/Quadratic/Minimum.lean)
  relates this definition to finite-dimensional covers.

One explicit choice, with deliberately large losses, is

$$
\begin{aligned}
A&=10^{1010}+\lceil\exp(10^{1000})\rceil,\\
B&=10^{60}+A+16(10^{51}+A)^4,\\
C&=10^{12}B+(8B)^{516},\\
c&=(10^{40}+8\,200\,000\,000+4C^2)^{-1}.
\end{aligned}
$$

## Proof guide

* **Quadratic threshold.** The theorem `quadratic_bound` proves the
  target equality whenever $k\ge1$, $10^{210}k\le q$, and
  $10^{29}k^2\le q$. The existence theorem `quadratic_threshold`
  follows with $C=10^{210}$ in $C(k+1)^2\le q$. These constants
  have not been optimized. The key step is `degree_barrier` in
  [MarkQuadratic.lean](FunctionFieldLRC/Quadratic/MarkQuadratic.lean).
  If $10^{22}D<q$, typical neighbors are coprime to the center.
  The small positive degree sum vanishes, so the terminal scale gives
  a contradiction.
* **Short lines (Section 5).** For every $\varepsilon>0$,
  `short_lines_epsilon` gives $K$ and $q_0$ depending only on
  $\varepsilon$. For a strict monic obstruction of size $N$ with
  $k\ge2$, $q\ge q_0$ and $11000000k\le q$, fewer than
  $\varepsilon N^2$ distinct-endpoint ordered pairs lie on lines
  containing more than $K$ family points. See
  [SecantFull.lean](FunctionFieldLRC/Quadratic/SecantFull.lean).
  For an integer $R\ge 1$ with $R>1/\varepsilon$, the proof takes
  $K=32\cdot 10^{48}R^4+1$ and $q_0=10^{40}R^4$.
  The proof is independent of the linear threshold. The descent uses
  the fixed-density version `short_lines` via `screened_short`.
* **An alternate proof of the geometric step.** The height-ball
  estimate controls the exceptional annulus in the conditional
  incidence count. The resulting uniform secant estimate is
  $qB(z)\le10000N$ at every exterior point. Two ratio tests give
  near closure under differences. The resulting additive subgroup
  already forces a projective blocking set. Identification of a
  subfield is unnecessary.
* **Marking and sieving (Section 7).** The modules prove existence of
  an energy-minimizing capped measure, the hit chart and its reduced
  numerator, a prime-power recurrence, and the monic rough proportion
  between $1/(4J)$ and $1/J$. A short-annihilator lemma and an
  orthogonal sieve bound the rough proportion on the shifted subspace
  by $512/J$. The numerator image for a simultaneous third hit is
  identified with such a subspace.
* **Low-degree relations (Section 7.4).** At a full-degree center,
  `mark_shape` and `mark_center_shape` prove the primitive coefficient
  restrictions. For each valid relation of degree $j<J$, with the
  hypotheses of `mark_count_low`, the number of joint marks is at most
  $q^{D-k-j}/J$. The proof encodes a joint mark by its first numerator
  and one extra quotient of degree below the common gcd degree.
* **Rich lines (Section 8.1).** Interpolation on a monomial box gives
  the rich-line bound directly for distinct directions in one affine
  chart. The weighted estimate follows by summing excess squares.
  The orientation estimate in `MarkOrient` uses symmetric weights.
* **Summing the small relations (Sections 8.2–8.4).** The orientation
  in [MarkLabelCost.lean](FunctionFieldLRC/Quadratic/MarkLabelCost.lean)
  pays for the choice of a divisor on one side. The types record total
  degree, cubic multiplicity and the number of distinct cubic factors.
  All primes of degree at least four go into a single group.
  [MarkDecay.lean](FunctionFieldLRC/Quadratic/MarkDecay.lean) uses
  factorial savings from the distinct cubic supports.
  [MarkUniform.lean](FunctionFieldLRC/Quadratic/MarkUniform.lean)
  combines the large-energy and remaining cases. Summation by
  [MarkGroup.lean](FunctionFieldLRC/Quadratic/MarkGroup.lean) gives the
  bound $A(1+D/q)|S|$ required in (25). The argument goes directly to
  this last bound without needing the finer intermediate expression
  in (25).
* **Descent (Sections 9 and 10).** The single and joint mark counts
  provide the hypotheses of `marking_of_small`. The proof constructs
  a symmetric kernel with a cutoff, controls each denominator cell,
  sums over slopes, obtains a short capturing list and transfers it
  to the original cover. At $J=k$ a positive entry would need a degree
  both at least $k$ and strictly less than $k$. Recompression contradicts
  minimality of the regular model.

Some module comments describe proof obligations at intermediate stages.
The inputs `SmallRelationStep`, `MarkingStep`,
`KernelStep` and `DescentStep` have all been supplied in this version.

## Reproduction

With Lean installed via elan, run the following from the repository root.
The project pins Lean and Mathlib to version 4.32.0.

```sh
lake exe cache get
lake build FunctionFieldLRC.LinearSecants
lake env lean LinearSecantsAudit.lean
lake env lean --run LinearSecantsReplay.lean
```

The imported project sources contain 39,657 lines.
The audit covers 4,645 declarations including 3,966 theorem declarations
across 321 project modules. All dependencies on axioms are among
`propext`, `Classical.choice`, and `Quot.sound`. This checks the proofs
of the declared statements, including statements with hypotheses.
See [the audit transcript](LinearSecantsAudit.txt).

The [kernel replay](LinearSecantsReplay.lean) builds an environment
with only Mathlib imported, then sends every safe, total local declaration
back through Lean's kernel. It rejects local axioms and checks that
each replayed name is present in the resulting kernel environment.
The replay checked 4,629 distinct declarations, including 3,954
distinct theorems. The audit counts 12 identical theorem declarations
more than once across modules. The four excluded compiler-generated
recursion helpers are listed in the [replay log](LinearSecantsReplay.txt). No theorem is excluded.

## AI assistance

AI tools generated much of the Lean code and helped develop the proof.
The repository includes the audit and replay scripts so that readers can
check the formal statements and proofs directly.
