# Finite-width first hitting for simultaneous MMNN gradient descent

## Scope and conventions

This paper is a mathematical exposition of the source proof ending in
MMNNTrain.finiteWidthFirstHitting, at commit c879b87. It follows the implemented
argument, including initialization, the population parametrix, and the stopped
path. Each numbered result links to its Lean owner and names its corresponding
declaration. Intermediate estimates are stated with their hypotheses; they
are not additional hypotheses of the main theorem. Standard spectral theory,
Gaussian integration, Taylor's theorem, Hölder's inequality, and measure theory
are reused in the forms supplied by Mathlib and the linked project lemmas.

Every result has an explicitly marked mathematical statement, followed by
the complete supporting Lean declaration headers (all explicit hypotheses and
conclusions, without tactic bodies), and then its mathematical proof.
Some expository lemmas combine several Lean contracts rather than corresponding
to a single declaration. Read source headers in namespace MMNNTrain and in
the imports, open declarations, and section-variable context of their linked
owner files. Named structures and predicates retain their source definitions.

This is a source-based exposition, not a new kernel-verification report.
It does not certify the post-relocation build. That verification boundary is
recorded in [the README](../README.md#verification). Complete Lean signatures
and the dependency map are in [the blueprint](../blueprint/PROOF_BLUEPRINT.md).

Throughout, the source measure and function space are

$$
d\nu(x)=\tfrac12\mathbf1_{[-1,1]}(x)\,dx,\qquad
\mathcal H=L^2(\nu;\mathbb R).
$$

An unqualified function norm means its $\mathcal H$ norm. The trainable
parameter norm is the ordinary product Euclidean/Frobenius norm, without
width-dependent rescaling.

## 1. Model and main theorem

There are $n$ inner features, $r$ hidden coordinates, and $n$ outer features:

$$
s_j(x)=\sin(w_jx+b_j),\qquad
\Theta_i(x)=c_i+\sum_{j=1}^na_{ij}s_j(x),
$$

$$
\phi_k(x)=B_k+\sum_{i=1}^rW_{ki}\Theta_i(x),\qquad
f_\vartheta(x)=C+\sum_{k=1}^nA_k\sin\phi_k(x).
$$

The blocks $(w,b,W,B)$ remain fixed. All coordinates of
$\vartheta=(C,A,c,a)$ are updated simultaneously. The fixed target $g$ is a
real trigonometric polynomial with $\|g\|=1$. The definitions are in
[Architecture.lean](../MMNNTrain/Model/Network/Architecture.lean) and
[PopulationLoss.lean](../MMNNTrain/Model/Calculus/PopulationLoss.lean):

$$
e_\vartheta=f_\vartheta-g,\qquad
\mathcal L(\vartheta)=\tfrac12\|e_\vartheta\|^2
=\tfrac14\int_{-1}^1(f_\vartheta(x)-g(x))^2\,dx.
\tag{1}
$$

All initialization coordinates are independent, with laws

$$
w_j,b_j\sim\operatorname{Unif}[-1,1],\quad
B_k\sim\operatorname{Unif}[-\pi,\pi],\quad W_{ki}\sim N(0,1/(3r)),
$$

$$
C,A_k,c_i,a_{ij}\sim N(0,1/(3n)).
\tag{2}
$$

Let $\mathbb P_{n,r}$ be this finite product law. No coordinate is resampled.
The actual trajectory and source-index loss are

$$
\vartheta_{m+1}=\vartheta_m-\eta_m\nabla\mathcal L(\vartheta_m),
\qquad L_m=\mathcal L(\vartheta_m).
\tag{3}
$$

### Theorem 1. Finite-width first hitting

Lean: [finiteWidthFirstHitting](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean).

**Mathematical statement.**

Fix $D,\zeta>0$ and choose, before choosing the target,

$$
\begin{aligned}
K&=D+3,\\
\lambda&=20K+6\zeta+10(D+1)+100,\\
Q&=\lambda+4K+1,\\
R&=7\lambda+3Q+\zeta+\tfrac14,\\
M_\eta&=2\lambda+\tfrac14,\\
M_T&=3\lambda+Q+\tfrac12.
\end{aligned}
\tag{4}
$$

All these exponents are positive. For every normalized target there is
$n_0\ge2$ such that for all $n\ge n_0$, setting

$$
\ell=\log n,\quad r=\lceil\ell^R\rceil,\quad
\Lambda=\ell^\lambda,\quad\mu=\ell^{-(Q+\lambda)},\quad
\varepsilon=\ell^{-\zeta},\quad H=\lfloor\ell^{M_T}\rfloor,
\tag{5}
$$

$$
\eta_0=\sqrt r\,\Lambda/n,\quad
\eta_\infty=1/(n\ell^{M_\eta}),\quad
\eta_m=\eta_\infty+(\eta_0-\eta_\infty)(\eta_\infty/\eta_0)^m,
\tag{6}
$$

there is a measurable event of probability at least $1-19\ell^{-D}$ on which
$L_1\le2$ and a least hitting index *among indices at least one* satisfies

$$
1\le\tau\le H,\quad L_\tau\le\varepsilon,\quad
L_m>\varepsilon\quad(1\le m<\tau),
\tag{7}
$$

$$
L_m\le e^{-\eta_\infty n\mu(m-1)/2}L_1\quad(1\le m\le\tau),
\tag{8}
$$

$$
\tau\le1+\left\lceil\frac4{\eta_\infty n\mu}
                     \log\frac{2L_1}{\varepsilon}\right\rceil_+.
\tag{9}
$$

Here the subscript $+$ denotes Lean's natural-number ceiling. Consequently
$\min_{0\le m\le H}L_m\le\varepsilon$. Neither geometric decay after $\tau$
nor least hitting including index zero is asserted.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [finiteWidthFirstHitting](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean#L190).

```lean
theorem finiteWidthFirstHitting
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta) :
    let K : ℝ := (D + 1) + 2
    let lambda : ℝ := 20 * K + 6 * zeta + 10 * (D + 1) + 100
    let Q : ℝ := lambda + 4 * K + 1
    let R : ℝ := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    let MT := selectedTimeExponent lambda Q lambda (1 / 4)
    0 < Q ∧ 0 < lambda ∧ 0 < R ∧ 0 < Mη ∧ 0 < MT ∧
    ∀ target : RealTrigPolynomial, populationNormSq target.eval = 1 →
      ∃ n0 : ℕ, 2 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
        let r := logarithmicHiddenRank R n
        let kick := etaKick n r ((Real.log (n : ℝ)) ^ lambda)
        let late := MMNNTrain.etaInfinity n Mη
        let mu := (Real.log (n : ℝ)) ^ (-(Q + lambda))
        1 - 19 * logarithmicTailTolerance n D ≤
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            (sourceFiniteWidthFirstHittingEvent target kick late mu
              (logarithmicTailTolerance n zeta) (logarithmicHorizon n MT))
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Sections 3–6 construct the initialization event and spatial
estimates. Sections 7–8 prove deterministic capture and discharge every
numerical premise. Section 9 supplies measurability, source indexing,
probability, and the eventual threshold. The proof is completed in Theorem 32.
$\square$

## 2. Differential identities and the literal first kick

Write $h_i(x)=\sum_kA_kW_{ki}\cos\phi_k(x)$.

### Lemma 2. The population vector field is the actual gradient

Lean: [isPopulationGradientAt_populationGradient](../MMNNTrain/Model/Calculus/PopulationGradientTheorem.lean).

**Mathematical statement.**

For continuous targets the coordinate formulas are

$$
\partial_C\mathcal L=\int e,\quad
\partial_{A_k}\mathcal L=\int e\sin\phi_k,\quad
\partial_{c_i}\mathcal L=\int eh_i,\quad
\partial_{a_{ij}}\mathcal L=\int eh_is_j.
\tag{10}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [isPopulationGradientAt_populationGradient](../MMNNTrain/Model/Calculus/PopulationGradientTheorem.lean#L18).

```lean
theorem isPopulationGradientAt_populationGradient {n r : ℕ}
    (fixed : FixedParameters n r) (target : ℝ → ℝ)
    (parameters : TrainableParameters n r) (htarget : Continuous target) :
    IsPopulationGradientAt fixed target parameters
      (populationGradient fixed parameters target)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Direct differentiation in a trainable direction $v$ gives

$$
Df_\vartheta[v](x)=v_C+\sum_kv_{A_k}\sin\phi_k(x)
+\sum_ih_i(x)\left(v_{c_i}+\sum_jv_{a_{ij}}s_j(x)\right).
$$

On a compact parameter segment and compact source interval, the integrand
and its derivatives have an integrable uniform majorant. Differentiating (1)
under the integral yields $D\mathcal L[v]=\int eDf[v]$. Interchange the
finite sums and integral. The resulting expression is the ordinary parameter
inner product of (10) with $v$, establishing the gradient contract. $\square$

### Lemma 3. Exact recursion and hidden first-update identity

Lean: [populationGradientTrajectory_exact_update](../MMNNTrain/Model/Network/InitializedRun.lean)
and [initializedPopulationGradientRun_hiddenCoordinate_one_eq_integral_innerKernel](../MMNNTrain/Model/Network/InitializedRun.lean).

**Mathematical statement.**

The initialized trajectory satisfies (3) pointwise. With
$I_n(x,y)=1+\sum_js_j(x)s_j(y)$, its hidden curve after the first update obeys

$$
\Theta_{1,i}(x)=\Theta_{0,i}(x)
-\eta_0\int e_0(y)h_{0,i}(y)I_n(x,y)\,d\nu(y).
\tag{11}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [populationGradientTrajectory_exact_update](../MMNNTrain/Model/Network/InitializedRun.lean#L42).

```lean
theorem populationGradientTrajectory_exact_update {n r : ℕ}
    (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (initial : TrainableParameters n r) (m : ℕ) :
    populationGradientTrajectory fixed target etaKick etaInfinity initial (m + 1) =
      simultaneousStep
        (populationGradientTrajectory fixed target etaKick etaInfinity initial m)
        (populationGradient fixed
          (populationGradientTrajectory fixed target etaKick etaInfinity initial m)
          target.eval)
        (learningRate etaKick etaInfinity m)
```

Source: [initializedPopulationGradientRun_hiddenCoordinate_one_eq_integral_innerKernel](../MMNNTrain/Model/Network/InitializedRun.lean#L120).

```lean
theorem initializedPopulationGradientRun_hiddenCoordinate_one_eq_integral_innerKernel
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hn : n ≠ 0) (x : ℝ) (i : Fin r) :
    hiddenCoordinate (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).trajectory 1) i x =
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        (n : ℝ) * etaKick *
          ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
            hiddenTangentCoefficient (decodeInitialization z).1
              (decodeInitialization z).2 i y *
            innerKernel (decodeInitialization z).1 x y ∂normalizedIntervalMeasure
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Natural recursion supplies the successor equation. Substitute the
$c_i$ and $a_{ij}$ coordinates of (10) into the updated hidden curve.
Its old terms give $\Theta_{0,i}$, and its new terms combine into (11).
The fixed coordinates do not change. This is the simultaneous update,
not a hidden-only update or an independent Gaussian substitute. $\square$

### Lemma 4. Tangent covariance and gradient energy

Lean: [populationGradient_pl_of_smoothSpectralLowFilter_and_movingKernel](../MMNNTrain/Model/Operators/PositiveRidgeActualMovingPL.lean),
using [NormalizedL2TangentOperator.lean](../MMNNTrain/Model/Operators/NormalizedL2TangentOperator.lean).

**Mathematical statement.**

The unnormalized tangent covariance $T_\vartheta$ is positive self-adjoint
and finite rank. Its normalized version $\mathsf K_\vartheta=T_\vartheta/n$
satisfies

$$
\|\nabla\mathcal L(\vartheta)\|^2
=\langle T_\vartheta e_\vartheta,e_\vartheta\rangle
=n\langle\mathsf K_\vartheta e_\vartheta,e_\vartheta\rangle.
\tag{12}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [populationGradient_pl_of_smoothSpectralLowFilter_and_movingKernel](../MMNNTrain/Model/Operators/PositiveRidgeActualMovingPL.lean#L396).

```lean
theorem populationGradient_pl_of_smoothSpectralLowFilter_and_movingKernel
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (entry parameters : TrainableParameters n r) (hn : n ≠ 0)
    {mu : ℝ} (hmu : 0 < mu) (chi : ℝ → ℝ)
    (hcut : TeXSmoothSpectralCutoff chi)
    (hmove : ‖normalizedL2TangentOperator fixed parameters -
        normalizedL2TangentOperator fixed entry‖ ≤ mu / 8)
    (hlow : ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu
        (residualL2 fixed parameters target.continuous_eval)‖ ≤
      ‖residualL2 fixed parameters target.continuous_eval‖ / 8) :
    (n : ℝ) * mu * populationLoss fixed parameters target.eval ≤
      trainableNormSq (populationGradient fixed parameters target.eval)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** For tangent coordinate features $t_\alpha$,
$T_\vartheta u=\sum_\alpha\langle u,t_\alpha\rangle t_\alpha$. Its quadratic
form is $\sum_\alpha\langle u,t_\alpha\rangle^2$, proving all operator
properties. At $u=e_\vartheta$, these coefficients are the gradient coordinates
from Lemma 2. Division by $n>0$ proves (12). The factor $n$ must therefore
remain in the later PL estimates. $\square$

## 3. Initialization, exact-score tails and the physical shell

Conditional arguments freeze the non-amplitude environment: fixed coordinates,
initial hidden coordinates, and output bias. The output amplitudes retain
their independent Gaussian law under this product decomposition. This is not
an independence claim about later, adapted iterates.

### Lemma 5. Product laws and initial residual control

Lean: [initializationCoordinate_hasLaw](../MMNNTrain/Model/Initialization/Initialization.lean)
and [eventually_initializationPaperInitialResidualLemma](../MMNNTrain/Paper/InitializedResidual.lean).

**Mathematical statement.**

Coordinate projection has the corresponding marginal in (2). For $D>0$,
eventually an event with failure at most $100(D+20)\ell^{-D}$ satisfies

$$
|C_0|\le1,\qquad\|A_0\|_2\le2,\qquad
\|e_0\|\le100(D+20)\sqrt{\log\ell}.
\tag{13}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [initializationCoordinate_hasLaw](../MMNNTrain/Model/Initialization/Initialization.lean#L130).

```lean
theorem initializationCoordinate_hasLaw (n r : ℕ)
    (i : InitializationCoordinate n r) :
    HasLaw (Function.eval i) (initializationMarginal n r i : Measure ℝ)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
```

Source: [eventually_initializationPaperInitialResidualLemma](../MMNNTrain/Paper/InitializedResidual.lean#L102).

```lean
theorem eventually_initializationPaperInitialResidualLemma
    {R D : ℝ} (hD : 0 < D)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      let E := initializationPaperInitialResidualGoodEvent R D n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real Eᶜ ≤
          100 * (D + 20) * δ ∧
      ∀ sample, sample ∈ E →
        |(decodeInitialization sample).2.outputBias| ≤ 1 ∧
        ‖(WithLp.toLp 2 (initializationOutputAmplitudeVector n r sample) :
          EuclideanSpace ℝ (Fin n))‖ ≤ 2 ∧
        ‖residualL2 (decodeInitialization sample).1 (decodeInitialization sample).2
          target.continuous_eval‖ ≤
            100 * (D + 20) * Real.sqrt (Real.log (Real.log (n : ℝ)))
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Coordinate projection of a finite product measure preserves the
specified marginal. Conditional on the environment, the initial output is a
Gaussian finite synthesis. Each feature has norm at most one, so its second
moment is bounded by the amplitude variance times the number of features.
The conditional source-output Gaussian norm bound gives the scheduled
$\sqrt{\log\ell}$ threshold. Integrate over environments and intersect with
the bias and amplitude-norm events. Add the target norm one by the triangle
inequality. Their scheduled tail ledger is bounded by $100(D+20)\ell^{-D}$
after increasing the width threshold. This result concerns $e_0$, not $e_1$.
$\square$

### Lemma 6. Conditional exact-score moments

Lean: [lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_rowCovariance_rowFourth](../MMNNTrain/Paper/ExactKickUpperMoment.lean).

**Mathematical statement.**

Freeze an environment satisfying the source row-covariance and row-fourth
bounds, and take a continuous score test bounded by one. If the residual
offset is bounded by $R_0>0$, put $a=r/(4R_0^2)$. For a coordinate
projection the normalized fourth-moment mass is $m_4=\sqrt2/r$.
Take a trace threshold $b\ge\sqrt{2/(3r)}$. For $s>0$, $p>0$, and
quadratic Laplace parameter $q$ satisfying $q\sqrt{m_4}/3\le1/2$ and
$q\ge6s$, the coordinate score $X$ has

$$
\mathbb E_A|X|^p\le C_s p\,s^{-p}\Gamma(p),\qquad
C_s=e^{sb}+2e^{s^2/(4a)}+2e^{q^2m_4/9}.
\tag{14}
$$

The displayed smallness test is the coordinate specialization of the source's
quadratic Laplace hypothesis; the conclusion is not asserted on arbitrary
environments.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_rowCovariance_rowFourth](../MMNNTrain/Paper/ExactKickUpperMoment.lean#L212).

```lean
theorem lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_rowCovariance_rowFourth
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ) (i : Fin r)
    (htarget : Continuous target) (hv : Continuous v)
    (hunit : ∀ y, |v y| ≤ 1) {R traceLevel tau rate p : ℝ}
    (hR : 0 < R)
    (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (hcov : paperOuterRowCovarianceBound
      (fun k j ↦ initialOuterWeightFromEnvironment e k j))
    (hfourth : exactKickOuterRowFourthBound
      (fun k j ↦ initialOuterWeightFromEnvironment e k j))
    (htrace : Real.sqrt
      (2 * (∑ j, (exactKickCoordinateProjectionVector i j) ^ 2) /
        (3 * (r : ℝ))) ≤ traceLevel)
    (htau : 0 ≤ tau)
    (hschedule : tau * Real.sqrt
      (Real.sqrt
        (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 *
          (∑ j, (exactKickCoordinateProjectionVector i j) ^ 2) ^ 2) /
        (n : ℝ)) / 3 ≤ 1 / 2)
    (hrate : 0 < rate) (hrateTau : 6 * rate ≤ tau) (hp : 0 < p) :
    let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
    let a : ℝ := (r : ℝ) / (4 * R ^ 2)
    let mass : ℝ := Real.sqrt
      (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 *
        (∑ j, (exactKickCoordinateProjectionVector i j) ^ 2) ^ 2) / (n : ℝ)
    let tailConstant : ℝ := Real.exp (rate * traceLevel) +
      2 * Real.exp (rate ^ 2 / (4 * a)) +
      2 * Real.exp (tau ^ 2 / 9 * mass)
    ∫⁻ z, ENNReal.ofReal
      (|initialHiddenKickScore e target (initializationOutputAmplitudeVector n r z) v i| ^ p)
      ∂μ ≤ ENNReal.ofReal (tailConstant * p * (1 / rate) ^ p * Real.Gamma p)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Expand the initial residual into its frozen offset and Gaussian
amplitude dependence. The score splits into a Gaussian linear term and a
quadratic Gaussian term with its trace contribution. Row covariance bounds
the linear variance; the row fourth bound controls the quadratic Laplace
transform. For $t\ge b$, the two-sided probability is bounded by
$2e^{-at^2}+2e^{-qt/6+q^2m_4/9}$. Completing the square gives
$-at^2\le s^2/(4a)-st$, and $q\ge6s$ handles the second term.
For $0<t<b$, the trivial bound one is below $e^{sb}e^{-st}$.
Thus $\mathbb P_A(|X|>t)\le C_se^{-st}$ for every $t>0$. Layer-cake and
$u=st$ give

$$
\mathbb E_A|X|^p=p\int_0^\infty t^{p-1}\mathbb P_A(|X|>t)\,dt
\le C_sp\int_0^\infty t^{p-1}e^{-st}\,dt=C_sp\,s^{-p}\Gamma(p).
$$

The later good-environment event discharges the displayed assumptions.
$\square$

### Lemma 7. Smooth finite-jet moments and scheduled upper tails

Lean: [lintegral_initialHiddenKickPointScoreH10RowEnergy_rpow_le](../MMNNTrain/Paper/ExactKickPointH10Moment.lean)
and [eventually_measureReal_exactKickPointH10ScheduledTail_le](../MMNNTrain/Paper/ExactKickPointH10ScheduledTail.lean).

**Mathematical statement.**

For $|\omega_j|\le1$, residual-offset bound $R_0\ge2$, $R_0^2\le r/4$,
and good row environments, the source's finite smooth $L^2$ jet energy $Y$
satisfies for $p\ge2$

$$
\mathbb E_AY^p\le6p(12\sqrt{11}R_0)^p\Gamma(p).
\tag{15}
$$

For $r=\lceil\ell^R\rceil$, $R\ge2$, and any $D,K_1>0$, the good-environment
complement and the excursions of the $r$ coordinate integrated jets at
indices $0,\ldots,8$, above $\ell^{K_1}/\sqrt r$, have eventual total
probability at most

$$
100(D+20)\ell^{-D}+2n^{-D}+\ell^{-D}.
\tag{16}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [lintegral_initialHiddenKickPointScoreH10RowEnergy_rpow_le](../MMNNTrain/Paper/ExactKickPointH10Moment.lean#L374).

```lean
theorem lintegral_initialHiddenKickPointScoreH10RowEnergy_rpow_le
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (htarget : Continuous target)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {R p : ℝ} (hR : 2 ≤ R)
    (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (hcov : paperOuterRowCovarianceBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hfourth : exactKickOuterRowFourthBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hRscale : R ^ 2 ≤ (r : ℝ) / 4) (hp : 2 ≤ p) :
    let μ : Measure (InitializationCoordinate n r → ℝ) :=
      initializationProbabilitySpace n r
    ∫⁻ z, ENNReal.ofReal
      (initialHiddenKickPointScoreH10RowEnergy e target
        (initializationOutputAmplitudeVector n r z) fixed htarget hn hfrequency ^ p)
      ∂μ ≤ ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * R) ^ p * Real.Gamma p)
```

Source: [eventually_measureReal_exactKickPointH10ScheduledTail_le](../MMNNTrain/Paper/ExactKickPointH10ScheduledTail.lean#L101).

```lean
theorem eventually_measureReal_exactKickPointH10ScheduledTail_le
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-D))
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      let G := exactKickUpperAmplitudeMomentGoodSampleEvent n r threshold
      μ.real (Gᶜ ∪ ⋃ ij : Fin r × Fin 9, {z |
        (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
          |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
            (nonAmplitudeEnvironmentTuple n r z) target.eval
            (initializationOutputAmplitudeVector n r z) ij.1 ij.2.1|}) ≤
        100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ + logarithmicTailTolerance n D
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Every derivative of $\sin(\omega x+\beta)$ is bounded by one
when $|\omega|\le1$. Apply Lemma 6 to the differentiated score tests.
Hölder on the source probability space bounds the coordinate $L^2$ moments;
the finite-coordinate power inequality bounds the sum of eleven jet
components. This produces (15), also for the derivative jets used in (16).
Here $H^{10}$ means a concrete finite smooth jet, not an assumed
identification with every weak Sobolev representative.

Choose the integer order $p=\lceil\log\ell\rceil+1$, rather than $\log n$.
Markov and $p\Gamma(p)=p!$ produce a factorial numerator. For
$D_*=D+R+5$, this numerator is eventually bounded by
$\ell^{K_1p-D_*}$: its logarithm is $O(p\log p)$, smaller than
$K_1p\log\ell-D_*\log\ell$. Integrating over good environments costs
$\ell^{-D_*}$ per coordinate/index; the union costs at most
$9r\ell^{-D_*}\le\ell^{-D}$. Add the good-environment complement's first
two charges in (16). No independence between these excursions is needed.
$\square$

### Lemma 8. Uniform lower bound for the actual compactified score

Lean: [exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_paperKickSlackRadius](../MMNNTrain/Initialization/Fields/ChordJets/InitializationFrozenHiddenTaylorChordJetPaperKickSlackExactScoreTail.lean).

**Mathematical statement.**

For $R\ge2$, $D\ge0$, and fixed $g$, the probability that the actual
compactified exact score has norm at most
$u_D=\ell^{-(D/3+3/8)}/40$ at some endpoint pair is eventually at most
$9\ell^{-D}$. Compactification includes the diagonal derivative limit.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_paperKickSlackRadius](../MMNNTrain/Initialization/Fields/ChordJets/InitializationFrozenHiddenTaylorChordJetPaperKickSlackExactScoreTail.lean#L366).

```lean
theorem exists_eventually_compactifiedExactScoreEndpointSmallEvent_le_paperKickSlackRadius
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial) :
    ∃ N₀ : ℕ, ∃ deltaEnv : ℝ, 0 < N₀ ∧ 0 < deltaEnv ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (compactifiedExactScoreEndpointSmallEvent target
            (logarithmicTailTolerance n (D / 3 + 3 / 8) / 40)) ≤
          ENNReal.ofReal (9 * logarithmicTailTolerance n D)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Select the source's finite Taylor cutoff and positive environment
tolerance. Its shared good event controls the finite-jet reference's energy,
the chart regularity, and the exact-score comparison. The calibrated
Gaussian reference/chart argument gives the continuum failure bound

$$
7\ell^{-D}+e^{-r}+(N+1)^2e^{-r/32},
\tag{17}
$$

with $N$ the chosen endpoint mesh resolution. The deterministic transfer is
as follows. The chart amplitude is at most $\ell$, so interpolation costs
at most $4\ell/N$. With $b_*>0$ the calibrated root of node energy and
$\eta_{\rm comp}$ the factorial Taylor comparison error, the schedules give

$$
4\ell/N\le b_*-b_*/4,\qquad
\eta_{\rm comp}\le b_*/8,\qquad
u_D<b_*/4-\eta_{\rm comp}.
$$

A small actual continuum score therefore forces a small reference at a grid
node or failure of a shared environment/chart estimate. Those shared failures
cost $7\ell^{-D}$. The calibrated Gaussian chart/node estimates supply the
remaining terms of (17), including their finite node union. At the scheduled
rank their sum is eventually at most $2\ell^{-D}$. This proves nine.
The reference is used with its explicit comparison error, not substituted
for the actual score without justification. $\square$

### Lemma 9. Normalized physical chord and derivative shell

Lean: [eventually_measureReal_normalizedRefinedPhysicalParametrixShell_lower](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean).
The chord components are
[eventually_measureReal_actualPostKickChordLower_normalizedShell_compl_le](../MMNNTrain/Paper/ExactKickPointH10ChordSchedule.lean)
and [eventually_measureReal_actualPostKickChordUpper_normalizedShell_compl_le](../MMNNTrain/Paper/ExactKickPointH10ChordSchedule.lean).

**Mathematical statement.**

Assume $R\ge2$, $D>0$, $(D+1)/3+3/8<2K_1$, and $10K_1<\lambda$.
Set $S=\ell^{2K_1}$, $\Lambda=\ell^\lambda$ and

$$
b_{\rm lo}=r\Lambda^2/(9S^2),\qquad b_{\rm hi}=3\sqrt r\,\Lambda S.
\tag{18}
$$

Uniformly over compactified chords, the first-kick divided-difference norm
is between $\sqrt{b_{\rm lo}}$ and $b_{\rm hi}$. Its tangent is
$b_{\rm hi}$-Lipschitz and its chord Taylor remainder is at most
$b_{\rm hi}|y-x|^2$. The joint failure is at most

$$
(200(D+20)+4)\ell^{-D}+4n^{-D}+10\ell^{-(D+1)}.
\tag{19}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [eventually_measureReal_normalizedRefinedPhysicalParametrixShell_lower](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean#L796).

```lean
theorem eventually_measureReal_normalizedRefinedPhysicalParametrixShell_lower
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K < lambda)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      1 - ((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) ≤
        μ.real {z | target.initializationPostFirstKickRefinedPhysicalParametrixShell
          scale z lower upper upper upper}
```

Source: [eventually_measureReal_actualPostKickChordLower_normalizedShell_compl_le](../MMNNTrain/Paper/ExactKickPointH10ChordSchedule.lean#L699).

```lean
theorem eventually_measureReal_actualPostKickChordLower_normalizedShell_compl_le
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hK : (D + 1) / 3 + 3 / 8 < 2 * K)
    (hlambda : (D + 1) / 3 + 3 / 8 + 1 < lambda)
    (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent n r target
          (ell ^ lambda)
          ((r : ℝ) * (ell ^ lambda) ^ 2 / (9 * (ell ^ (2 * K)) ^ 2)))ᶜ ≤
        10 * logarithmicTailTolerance n (D + 1)
```

Source: [eventually_measureReal_actualPostKickChordUpper_normalizedShell_compl_le](../MMNNTrain/Paper/ExactKickPointH10ChordSchedule.lean#L747).

```lean
theorem eventually_measureReal_actualPostKickChordUpper_normalizedShell_compl_le
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (hdominance : (1 / 2 : ℝ) < lambda + 2 * K)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target
          (ell ^ lambda) (3 * Real.sqrt (r : ℝ) * ell ^ lambda * ell ^ (2 * K)))ᶜ ≤
        100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ + 2 * logarithmicTailTolerance n D
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Taking the divided difference of (11) subtracts
$\sqrt r\,\Lambda$ times the exact compactified score from the initialized
chord. Lemma 8 at exponent $D+1$ and the initial chord envelope give norm
at least $\sqrt r(\ell^{\lambda-a}/40-\ell)$, with
$a=(D+1)/3+3/8$. Since $a<2K_1$ and $a+1<\lambda$, the parentheses
eventually exceed $\ell^{\lambda-2K_1}/3$. Squaring gives (18)'s lower
bound, with total failure $10\ell^{-(D+1)}$.

For the upper bounds, combine Lemma 7 with the initialized curve envelope.
The exact correction to derivatives two through eight has norm at most
$3\sqrt r\,\Lambda\ell^{K_1}$. The initial derivative contributes
$\sqrt r(b_{\rm node}+\sqrt{b_{\rm energy}}\sqrt{n4^{11}}/N_{\rm init})$.
The scheduled initial mesh $N_{\rm init}=n^2$ and logarithmic envelopes
absorb these terms into $b_{\rm hi}$. In particular, the second derivative
bounds tangent variation by the fundamental theorem of calculus;
integrating tangent variation gives the quadratic remainder.

The upper chord event costs $100(D+20)\ell^{-D}+2n^{-D}+2\ell^{-D}$.
The derivative event costs $(100(D+20)+2)\ell^{-D}+2n^{-D}$.
Add these charges and the lower-shell charge to obtain (19). $\square$

## 4. Deterministic analytic nets and population renewal

### Lemma 10. Factorial approximation of the required curve jets

Lean: [analyticSineCurve_finiteJet_taylor_approximation](../MMNNTrain/Initialization/Compression/Taylor/InitializationDeterministicAnalyticCurveNet.lean).

**Mathematical statement.**

For $\Psi(x)=c+\sum_ja_j\sin(\omega_jx+\beta_j)$, $|\omega_j|\le1$,
$\|a\|_F^2=\sum_j\|a_j\|_2^2$, every derivative index $m$, degree $d$,
and $x\in[-1,1]$ satisfy

$$
\|\Psi^{(m)}(x)-\operatorname{Taylor}_{-1,d}(\Psi^{(m)})(x)\|_2
\le\sqrt n\,\|a\|_F\,2^{d+1}/d!.
\tag{20}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [analyticSineCurve_finiteJet_taylor_approximation](../MMNNTrain/Initialization/Compression/Taylor/InitializationDeterministicAnalyticCurveNet.lean#L210).

```lean
theorem analyticSineCurve_finiteJet_taylor_approximation
    {n r : ℕ} (N₀ d : ℕ)
    (c : EuclideanSpace ℝ (Fin r)) (a : Fin n → EuclideanSpace ℝ (Fin r))
    (ω β : Fin n → ℝ) (hω : ∀ j, |ω j| ≤ 1) :
    ∀ m ≤ N₀, ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv m (analyticSineCurve c a ω β) x -
          taylorWithinEval (iteratedDeriv m (analyticSineCurve c a ω β)) d
            (Icc (-1 : ℝ) 1) (-1) x‖ ≤
        (Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a) *
          2 ^ (d + 1) / d.factorial
```
<!-- END SOURCE STATEMENTS -->

**Proof.** A positive-order derivative is a sum of the coefficient vectors
times $\omega_j^q\sin(\omega_jx+\beta_j+q\pi/2)$, so Cauchy–Schwarz gives
the derivative norm bound $\sqrt n\|a\|_F$. Apply vector-valued Taylor
on $[-1,1]$ to $\Psi^{(m)}$. The source uses the valid coarse denominator
$d!$, and $|x+1|\le2$ gives (20). The constant $c$ does not enter the
positive-order derivative controlling the remainder. One degree thus
controls all finitely many needed jets. $\square$

### Lemma 11. Exact Gaussian covariance and weighted mixed kernel

Lean: [integral_outerFeatureRowPair_sine_hiddenCurve_eq_postKickPopulationKernel](../MMNNTrain/Initialization/EntryKick/PopulationGaussian/InitializationPostKickPopulationGaussianCovarianceParametrix.lean)
and [norm_postKickMixedCurvePopulationWeightedCosSinVector_eq](../MMNNTrain/Paper/DeterministicTubeRenewal.lean).

**Mathematical statement.**

For a deterministic curve $\Psi$, the population kernel is

$$
G_\Psi(x,y)=\tfrac12e^{-\|\Psi(x)-\Psi(y)\|_2^2/(6r)}.
\tag{21}
$$

For deterministic $a,b\in\mathbb R^r$, with $\sigma^2=1/(3r)$,

$$
\mathbb E_{B,W}[W\cos(B+W\cdot a)\sin(B+W\cdot b)]
=-\tfrac{\sigma^2}{2}(a-b)e^{-\sigma^2\|a-b\|_2^2/2}.
\tag{22}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [integral_outerFeatureRowPair_sine_hiddenCurve_eq_postKickPopulationKernel](../MMNNTrain/Initialization/EntryKick/PopulationGaussian/InitializationPostKickPopulationGaussianCovarianceParametrix.lean#L38).

```lean
theorem integral_outerFeatureRowPair_sine_hiddenCurve_eq_postKickPopulationKernel
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta : ℝ → Fin r → ℝ) (x y : ℝ) :
    (∫ p, Real.sin (p.1 + ∑ i, p.2 i * Theta x i) *
      Real.sin (p.1 + ∑ i, p.2 i * Theta y i)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      postKickPopulationGaussianCovarianceKernel r Theta x y
```

Source: [norm_postKickMixedCurvePopulationWeightedCosSinVector_eq](../MMNNTrain/Paper/DeterministicTubeRenewal.lean#L334).

```lean
theorem norm_postKickMixedCurvePopulationWeightedCosSinVector_eq
    {r : ℕ} (a b : Fin r → ℝ) :
    ‖(WithLp.toLp 2 (postKickMixedCurvePopulationWeightedCosSinVector r a b) :
        EuclideanSpace ℝ (Fin r))‖ =
      (outerWeightVariance r : ℝ) *
        Real.sqrt (∑ i, (a i - b i) ^ 2) / 2 *
        Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2))
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Phase averaging changes the sine–sine product into half a cosine
of $W\cdot(a-b)$, and the cosine–sine product into half a sine of
$W\cdot(b-a)$. The Gaussian characteristic function gives
$\mathbb E\cos(W\cdot d)=e^{-\sigma^2\|d\|_2^2/2}$. Differentiate in
$d$ for (22); Gaussian integrability justifies doing so. Its vector norm is
$\sigma^2\|a-b\|_2e^{-\sigma^2\|a-b\|_2^2/2}/2$.
These are population integrals, not assertions that an adapted curve is
independent of its original sample rows. $\square$

### Lemma 12. Renewal envelopes

Lean: [norm_postKickMixedCurvePopulationWeightedCosSinVector_le_renewal_envelope](../MMNNTrain/Paper/DeterministicTubeRenewal.lean).

**Mathematical statement.**

A nonnegative prefactor at most $n^2$, multiplied by $e^{-v/216}$ with
$v\ge5000\log n$, is at most $n^{-21}$. In particular the weighted vector
in (22) meets this bound under its source prefactor/separation hypotheses.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [norm_postKickMixedCurvePopulationWeightedCosSinVector_le_renewal_envelope](../MMNNTrain/Paper/DeterministicTubeRenewal.lean#L397).

```lean
theorem norm_postKickMixedCurvePopulationWeightedCosSinVector_le_renewal_envelope
    {n r : ℕ} (hn : 1 ≤ n) (a b : Fin r → ℝ)
    (hprefactor : (outerWeightVariance r : ℝ) *
      Real.sqrt (∑ i, (a i - b i) ^ 2) / 2 ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤
      216 * ((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) :
    ‖(WithLp.toLp 2 (postKickMixedCurvePopulationWeightedCosSinVector r a b) :
        EuclideanSpace ℝ (Fin r))‖ ≤ Real.exp (-21 * Real.log n)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** The product is at most $e^{2\log n-v/216}\le e^{-21\log n}$.
Substitute the exact Gaussian formulas of Lemma 11 for the particular
population terms. $\square$

### Lemma 13. A single analytic-net event for the adapted first-kick curve

Lean: [eventually_measureReal_analyticCurveNetGoodEvent_renewalSchedule_lower](../MMNNTrain/Initialization/EntryKick/Schedules/InitializationPostKickMixedNetDiagonalSchedule.lean).

**Mathematical statement.**

For fixed target, $R>0$, $D>0$, and auxiliary integer $D_{\rm net}$,
the implemented deterministic Taylor/endpoint grid gives an event
$\mathcal N$ with eventual failure at most

$$
\ell^{-D}+e^{-n^{1/5}/4}.
\tag{23}
$$

It includes full-entry coordinate bounds and every covariance test on the
grid. The degree is analyticCurveNetTaylorDegree $(41+D_{\rm net})\,n$;
the coefficient parameter is analyticCurveNetPolynomialGridParameter $40\,n$;
there are $N+1=n^{25}$ source points; the accuracy is $n^{-2/5}$.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [eventually_measureReal_analyticCurveNetGoodEvent_renewalSchedule_lower](../MMNNTrain/Initialization/EntryKick/Schedules/InitializationPostKickMixedNetDiagonalSchedule.lean#L419).

```lean
theorem eventually_measureReal_analyticCurveNetGoodEvent_renewalSchedule_lower
    (target : RealTrigPolynomial) (Dnet : ℕ) {R Dtail : ℝ}
    (hR : 0 < R) (hDtail : 0 < Dtail) (expansion : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B B W B target (expansion n)
      let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B (expansion n)
      1 - (δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickAnalyticCurveNetGoodEvent n r d L (n ^ 25 - 1)
            B B W B radius step (postKickMixedRenewalHoeffdingAccuracy n))
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Quantize the $r(d+1)$ Taylor coefficients. There are
$(L+1)^{r(d+1)}$ grid curves; the mixed two-curve grid has the square of
that cardinality. For a fixed curve/endpoint pair, independent bounded
outer-row products satisfy the two-sided Hoeffding mean bound
$2e^{-n\epsilon_{\rm net}^2/2}$. The mixed union bound is

$$
2(L+1)^{2r(d+1)}(N+1)^2e^{-n\epsilon_{\rm net}^2/2}.
\tag{24}
$$

The logarithm of its prefactor, under the selected degree and coefficient
grid, is bounded by a fixed power of $\log n$ and is eventually at most
$n^{1/5}/4$. Since $n\epsilon_{\rm net}^2=n^{1/5}$, (24) is at most
$e^{-n^{1/5}/4}$. The single-curve test is the diagonal pair of this
mixed grid. Full-entry failure contributes $\ell^{-D}$.

Lemma 10 and the entry coefficient bounds put the actual first-kick curve
inside this deterministic cover. That curve may depend on all sample rows:
the event tested every grid curve before selecting it. This uniform
construction is what allows the adapted first kick. $\square$

### Lemma 14. Empirical-to-population operator transfer

Lean: [norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_of_analyticCurveNet](../MMNNTrain/Initialization/EntryKick/Fields/InitializationPostKickAnalyticCurveNetOperatorBound.lean).

**Mathematical statement.**

On $\mathcal N$, let $C_{\rm out}$ be normalized empirical output-feature
covariance and $G$ the operator with (21) at the actual first-kick curve.
For the source's common coordinate envelope $C_*$, grid Lipschitz bound
$L_*$, outer coordinate cap $W_*$, and curve approximation error $a_*$,

$$
\|C_{\rm out}-G\|\le
\epsilon_{\rm net}+(rW_*+C_*/3)(2a_*+4L_*/N).
\tag{25}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_of_analyticCurveNet](../MMNNTrain/Initialization/EntryKick/Fields/InitializationPostKickAnalyticCurveNetOperatorBound.lean#L54).

```lean
theorem norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_of_analyticCurveNet
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H step epsilon : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (hreach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon) :
    ‖initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤
      epsilon +
        ((r : ℝ) * W +
          postKickAnalyticCurveCommonEnvelope n r d L
            (postFirstKickHiddenWeightCoordinateUpper
              n r B A W H target expansion)
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B A W H target expansion) step / 3) *
        (2 * postKickAnalyticCurveGridApproximationError n r d
            (postFirstKickHiddenWeightCoordinateUpper
              n r B A W H target expansion) step +
          postKickAnalyticCurveGridLipschitz r d L
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B A W H target expansion) step * (4 / N))
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Moving the actual curve to a coefficient-grid curve costs
$a_*$ at each endpoint. Moving its endpoints to the source grid costs
$4L_*/N$. Sine-product and Gaussian-kernel Lipschitz bounds give the
combined coefficient $rW_*+C_*/3$. Add the grid test's error
$\epsilon_{\rm net}$. This bounds the kernel uniformly. Since $\nu$ has
total mass one, Cauchy–Schwarz bounds the associated integral-operator norm
by the same number. The right side is deterministic once the caps and
schedule are fixed. $\square$

## 5. The target parametrix and actual entry event

The target space here is precisely
$V_g=\operatorname{span}\{1,g\}\subset\mathcal H$; see
[TargetL2Subspace.lean](../MMNNTrain/Model/Target/TargetL2Subspace.lean).
It is not a simultaneous estimate on all trigonometric polynomials. The
constant generator is needed because the residual contains $C_0-g$.

### Lemma 15. Local Gaussian reconstruction with the boundary layer included

Lean: [norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_radialLocalizedRadius](../MMNNTrain/Initialization/EntryKick/Schedules/InitializationPostKickRefinedPhysicalShellSafeBudget.lean)
and [eventually_radialLocalizedRadius_le_logRate](../MMNNTrain/Initialization/EntryKick/Schedules/InitializationPostKickRefinedPhysicalShellSafeBudget.lean).

**Mathematical statement.**

On Lemma 9's shell, for each fixed $v=a-bg$, the population hard-cutoff
parametrix constructs $q_v$ with $\|v-Gq_v\|\le t\ell^{-s}$ eventually,
for any $t>0$, $s\ge0$ such that $10K_1+2s<\lambda$. The threshold may
depend on the target and the fixed coefficients and tolerance.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_radialLocalizedRadius](../MMNNTrain/Initialization/EntryKick/Schedules/InitializationPostKickRefinedPhysicalShellSafeBudget.lean#L1656).

```lean
theorem norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_radialLocalizedRadius
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial) (expansion cutoff : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    {lower upper tangentLipschitz remainder scale U a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hL : 0 ≤ tangentLipschitz) (hM : 0 ≤ remainder)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hcutoff : 0 ≤ cutoff) (h2cutoff : 2 * cutoff ≤ 2) (hwindow : U / scale ≤ cutoff)
    (hzShell : initializationPostFirstKickRefinedPhysicalParametrixShell
      target expansion z lower upper tangentLipschitz remainder)
    (hcalibration : remainder * (U / scale) ≤ Real.sqrt lower / 2) :
    ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
      (a := a) (b := b) hr target expansion hlower hupper hscale hcutoff
        hzShell.1 hzShell.2.1‖ ≤
      initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius r target
        lower upper tangentLipschitz remainder scale U cutoff a b
```

Source: [eventually_radialLocalizedRadius_le_logRate](../MMNNTrain/Initialization/EntryKick/Schedules/InitializationPostKickRefinedPhysicalShellSafeBudget.lean#L1793).

```lean
theorem eventually_radialLocalizedRadius_le_logRate
    (target : RealTrigPolynomial) {K lambda a b rate tolerance : ℝ}
    (hK : 0 ≤ K) (hrate : 0 ≤ rate) (hgap : 10 * K + 2 * rate < lambda)
    (htolerance : 0 < tolerance) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, r ≠ 0 →
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      let U := 40 * S * Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      let cutoff := 160 * ell ^ (2 * K - lambda) *
        Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      initializationPostFirstKickRadialLocalizedAffineHardCutoffDefectRadius r target
        lower upper upper upper scale U cutoff a b ≤ tolerance * ell ^ (-rate)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Set $t_x=\Theta_1'(x)$ and use scale $\Lambda$. The local tangent
Gaussian mass is

$$
m(x)=\frac14\sqrt{\frac{\pi}{\|t_x\|_2^2/(6r\Lambda^2)}}.
$$

The uncut candidate is $\Lambda v(x)/m(x)$. Cut it to
$[-1+d_*,1-d_*]$, with

$$
U=40S\sqrt{(\lambda+10K_1+1)\log\ell},\qquad
d_*=160\ell^{2K_1-\lambda}
                 \sqrt{(\lambda+10K_1+1)\log\ell}=4U/\Lambda.
\tag{26}
$$

Under $y=x+u/\Lambda$, the covariance action carries a factor $1/4$:
one half from the phase average and one half from $\nu$. The full tangent
Gaussian integral therefore reconstructs $v(x)$ exactly by the definition
of $m$. For $|u|\le U$, compare the nonlinear chord with its tangent.
The shell's quadratic remainder controls the Gaussian exponent error;
tangent Lipschitz control bounds variation of $m^{-1}v$. The local-window
calibration $b_{\rm hi}U/\Lambda\le\sqrt{b_{\rm lo}}/2$ leaves a positive
Gaussian majorant. Its absolute moments bound the local errors. The two
tails outside the window are bounded by Gaussian tail integrals. Substitution
of (18) bounds this interior error by
$C(g,a,b)\ell^{10K_1-\lambda}$.

The endpoint layer is a separate error. The localized Schur estimate bounds
its squared $L^2$ contribution by

$$
\left(V+\frac{b_{\rm hi}}{\sqrt{b_{\rm lo}}}V\right)^2\,2d_*,
\qquad V=|a|+|b|\operatorname{coefficientSum}(g).
\tag{27}
$$

Here $b_{\rm hi}/\sqrt{b_{\rm lo}}=9S^2=9\ell^{4K_1}$, so (27) is
$O(\ell^{10K_1-\lambda}\sqrt{\log\ell})$. The strict gap
$10K_1+2s<\lambda$ makes it eventually at most
$t^2\ell^{-2s}/2$. The squared interior error meets the other half of
the same budget. Add the integrals on the two source regions and take a
square root. This proves the result without dropping the endpoints or
introducing an extra rank factor in their boundary charge. $\square$

### Lemma 16. Uniform reconstruction on the two-generator target space

Lean: [norm_and_defect_safeHardCutoffParametrix_le_allTargets](../MMNNTrain/Initialization/EntryKick/Covariance/InitializationPostKickAnalyticCurveNetSafeParametrixRidge.lean)
and [eventually_normalizedPhysicalShell_analyticNet_safeParametrixLogBudget](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean).

**Mathematical statement.**

A linear parametrix $Q_g$ on $V_g$ has constants $B_g>0$ and $d_g\ge0$
such that

$$
\|Q_gv\|\le B_g\|v\|,\qquad
\|v-GQ_gv\|\le d_g\|v\|.
\tag{28}
$$

Writing $\eta_{\rm op}$ for (25)'s right side, the schedule gives
$d_g+\eta_{\rm op}B_g\le\ell^{-s}/2$ eventually on the shell/net event,
under the gap in Lemma 15.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [norm_and_defect_safeHardCutoffParametrix_le_allTargets](../MMNNTrain/Initialization/EntryKick/Covariance/InitializationPostKickAnalyticCurveNetSafeParametrixRidge.lean#L144).

```lean
theorem norm_and_defect_safeHardCutoffParametrix_le_allTargets
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    let Q := initializationPostFirstKickTargetHardCutoffParametrixOperator
      hr target expansion hlower hupper hscale hd hzLower hzUpper
    ‖Q f‖ ≤ initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper * ‖f‖ ∧
      ‖f - postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) (Q f)‖ ≤
        initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hd hzLower hzUpper * ‖f‖
```

Source: [eventually_normalizedPhysicalShell_analyticNet_safeParametrixLogBudget](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean#L976).

```lean
theorem eventually_normalizedPhysicalShell_analyticNet_safeParametrixLogBudget
    {R D K lambda rate : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K + 2 * rate < lambda)
    (hrate : 0 ≤ rate)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      let cutoff := 160 * ell ^ (2 * K - lambda) *
        Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      let δ := logarithmicTailTolerance n D
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B B W B target scale
      let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
      let epsilon := postKickMixedRenewalHoeffdingAccuracy n
      let net := initializationPostKickAnalyticCurveNetGoodEvent
        n r d L (n ^ 25 - 1) B B W B radius step epsilon
      let shell := {z | target.initializationPostFirstKickRefinedPhysicalParametrixShell
        scale z lower upper upper upper}
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∃ (hr : r ≠ 0) (hlower : 0 < lower) (hupper : 0 ≤ upper)
        (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff),
        (1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
          μ.real (shell ∩ net)) ∧
        ∀ z ∈ shell ∩ net, ∃ hz : target.initializationPostFirstKickRefinedPhysicalParametrixShell
          scale z lower upper upper upper,
          z ∈ net ∧
          RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
              hr target scale hlower hupper hscale hcutoff hz.1 hz.2.1 +
            initializationPostKickAnalyticCurveNetOperatorError
                n r d L (n ^ 25 - 1) B B W B step epsilon target scale *
              RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
                hr target scale hlower hupper hscale hcutoff hz.1 hz.2.1 ≤ (1 / 2 : ℝ) * ell ^ (-rate)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Take the constant basis vector and centered target
$g_c=g-\langle g,1\rangle1$. They are orthogonal. If $E_c=\|g_c\|^2>0$,
their coordinates in $v$ are bounded by $\|v\|$ and $E_c^{-1/2}\|v\|$.
Consequently the sum of the two basis candidate norms, with that weight,
controls $\|Q_gv\|$, and the corresponding weighted sum of basis defects
controls the reconstruction defect. If $E_c=0$, the target space is the
constant span and the source constructs the constant candidate alone.
There is no positive-centered-energy hypothesis in Theorem 1.
Adding one to the norm majorant makes the safe $B_g$ strictly positive.

In the nonconstant case choose each basis defect tolerance
$1/(4(1+E_c^{-1/2}))$; the constant case uses its one basis estimate.
Lemma 15 makes $d_g\le\ell^{-s}/4$. Lemma 14, with the factorial degree
and polynomial meshes, bounds its error times the explicit candidate norm
radius by $\ell^{-s}/4$. Thus the transferred empirical reconstruction
remainder has the asserted half-budget. $\square$

### Lemma 17. Ridge control and transfer to the full tangent operator

Lean: [postFirstKickOutputRidgeQuadratic_le_of_safeHardCutoffParametrix](../MMNNTrain/Model/Operators/PositiveRidgeLowFilterWidthOrder.lean)
and [eventually_measureReal_normalizedPhysicalShell_fullActualTargetLowFilter_lower](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean).

**Mathematical statement.**

For $v\in V_g$, $d=d_g+\eta_{\rm op}B_g$, and ridge $\rho_{\rm ridge}>0$,

$$
\rho_{\rm ridge}
\langle(C_{\rm out}+\rho_{\rm ridge}I)^{-1}v,v\rangle
\le[2\rho_{\rm ridge}B_g(1+d)+4d^2]\|v\|^2.
\tag{29}
$$

The squared full-tangent rational-filter norm at this normalized ridge is
bounded by the same expression. At
$\rho_{\rm ridge}=\ell^{-(2\lambda+4K_1+1)}$, its coefficient is eventually
at most $2\ell^{-2s}$ when $10K_1+2s<\lambda$.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [postFirstKickOutputRidgeQuadratic_le_of_safeHardCutoffParametrix](../MMNNTrain/Model/Operators/PositiveRidgeLowFilterWidthOrder.lean#L344).

```lean
theorem postFirstKickOutputRidgeQuadratic_le_of_safeHardCutoffParametrix
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion : ℝ) {lower upper scale cutoff etaError mu : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) (herror : 0 ≤ etaError) (hmu : 0 < mu)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hoperator : ‖initializationPostFirstKickOutputFeatureCovariance
        target (etaKick n r expansion) z - postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ etaError)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    let B := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper
    let ε := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper + etaError * B
    mu * inner ℝ (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
      target (etaKick n r expansion) z mu hmu f) f ≤
      (2 * mu * B * (1 + ε) + 4 * ε ^ 2) * ‖f‖ ^ 2
```

Source: [eventually_measureReal_normalizedPhysicalShell_fullActualTargetLowFilter_lower](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean#L1383).

```lean
theorem eventually_measureReal_normalizedPhysicalShell_fullActualTargetLowFilter_lower
    {R D K lambda rate : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K)
    (hlambda : 10 * K + 2 * rate < lambda) (hrate : 0 ≤ rate)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∃ (hn : n ≠ 0) (hrho : 0 < rho),
        1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
        μ.real {z : InitializationCoordinate n r → ℝ |
          ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
            ‖positiveRidgeLowFilter
                (populationL2TangentOperator (decodeInitialization z).1
                  (simultaneousStep (decodeInitialization z).2
                    (populationGradient (decodeInitialization z).1
                      (decodeInitialization z).2 target.eval) (etaKick n r scale)))
                (populationL2TangentOperator_quadratic_nonneg (decodeInitialization z).1
                  (simultaneousStep (decodeInitialization z).2
                    (populationGradient (decodeInitialization z).1
                      (decodeInitialization z).2 target.eval) (etaKick n r scale)))
                (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hrho) f‖ ^ 2 ≤
              2 * (Real.log (n : ℝ)) ^ (-2 * rate) * ‖f‖ ^ 2}
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Let $q=Q_gv$, $r_v=v-C_{\rm out}q$, and
$R_\rho=(C_{\rm out}+\rho_{\rm ridge}I)^{-1}$. Lemmas 14 and 16 give
$\|r_v\|\le d\|v\|$. Spectral calculus gives
$\rho_{\rm ridge}R_\rho\le I$ and $C_{\rm out}R_\rho\le I$.
Apply the squared triangle bound to
$\sqrt{\rho_{\rm ridge}R_\rho}(C_{\rm out}q+r_v)$:

$$
\rho_{\rm ridge}\langle R_\rho v,v\rangle
\le2\rho_{\rm ridge}\langle C_{\rm out}q,q\rangle+2\|r_v\|^2
\le[2\rho_{\rm ridge}B_g(1+d)+2d^2]\|v\|^2.
$$

Weakening $2d^2$ to $4d^2$ yields (29). The full normalized tangent
covariance dominates its output-feature block. Positive resolvents reverse
this order, transferring the ridge quadratic form. The scalar inequality
$(\rho/(t+\rho))^2\le\rho/(t+\rho)$ bounds the squared rational-filter
norm by that form. Finally use Lemma 16's remainder budget and the
source's explicit parametrix norm radius in its scalar low-filter
coefficient estimate. This makes the coefficient at most $2\ell^{-2s}$.
The rational filter is not being identified with a spectral cutoff.
$\square$

### Lemma 18. Filtered residual and absolute loss at the actual entry point

Lean: [eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_le_paperRate](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean).
The absolute-loss component is
[eventually_exists_paperScheduledFirstUpdateLoss_le_two_event_of_largeKickExponent](../MMNNTrain/Paper/ExactKickPointScoreScheduledClosure.lean).

**Mathematical statement.**

For (4), eventually an event $\mathcal E$ of probability at least
$1-\ell^{-D}$ satisfies, uniformly in the late rate,

$$
L_1\le2,\qquad\|P_0e_1\|\le\sqrt\varepsilon/32.
\tag{30}
$$

$P_0$ is the cutoff low filter of $\mathsf K_{\vartheta_1}$ at scale $\mu$.
Its admissible scalar cutoff obeys $0\le\chi\le1$ on $[0,\infty)$,
$\chi=1$ below one, $\chi=0$ above two, and $\chi\ge1/2$ on $[1,3/2]$.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_le_paperRate](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean#L1870).

```lean
theorem eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_le_paperRate
    {R D zeta : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let confidence := D + 1
    let K := confidence + 2
    let lambda := 20 * K + 6 * zeta + 10 * confidence + 100
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        1 - logarithmicTailTolerance n D ≤
          μ.real {z : InitializationCoordinate n r → ℝ |
            ∀ etaInfinity : ℝ,
            ‖normalizedTangentSmoothSpectralLowFilter
              (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
              ((initializedPopulationGradientRun target
                (etaKick n r scale) etaInfinity z).postEntryTrajectory 0) chi rho
              (residualL2
                (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
                ((initializedPopulationGradientRun target
                  (etaKick n r scale) etaInfinity z).postEntryTrajectory 0)
                target.continuous_eval)‖ ≤
                Real.sqrt (logarithmicTailTolerance n zeta) / 32 ∧
              initializedMMNNPostEntryLoss target (etaKick n r scale) etaInfinity z 0 ≤ 2}
```

Source: [eventually_exists_paperScheduledFirstUpdateLoss_le_two_event_of_largeKickExponent](../MMNNTrain/Paper/ExactKickPointScoreScheduledClosure.lean#L3076).

```lean
theorem eventually_exists_paperScheduledFirstUpdateLoss_le_two_event_of_largeKickExponent
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    {R D lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (Dnet : ℕ)
    (hlambda : 2 * (((D + 1) + 5) / 3 + 3 / 4) + 2 ≤ lambda) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let expansion := (Real.log (n : ℝ)) ^ lambda
      ∃ goodEvent : Set (InitializationCoordinate n r → ℝ),
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          goodEventᶜ ≤ 2 * logarithmicTailTolerance n D ∧
        ∀ etaInfinity z, z ∈ goodEvent →
          initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ 2
```
<!-- END SOURCE STATEMENTS -->

**Proof.** The exact first-update output residual decomposes into target/bias,
the old-amplitude field evaluated at the new curve, and the output-bias and
output-amplitude corrections. The first term belongs to $V_g$. Lemma 17,
the scalar domination of cutoff by rational-ridge multipliers, and the initial
bias bound make its filtered norm at most $\sqrt\varepsilon/96$.
The mixed-net renewal field bound, including its actual/reference comparison
and Gaussian tail, gives the same bound for the old-amplitude field. The
exact correction estimates bound the sum of correction norms by
$\sqrt\varepsilon/96$. A cutoff is a contraction, so these bounds sum to
$\sqrt\varepsilon/32$.

For the unfiltered loss, the first-update construction instead supplies

$$
\|C_0-g\|\le9/8,\qquad
\|\text{old-amplitude field at the new curve}\|\le3/4,\qquad
\|\text{two corrections}\|\le1/8.
$$

The sum is two, giving $L_1\le2$ by (1).
The late rate does not affect the first update. The initial kick exponent
for this construction is $\lambda_*(d)=2((d+6)/3+3/4)+2$.
For a larger required $\lambda$, allocate confidence
$d'=d+\tfrac32(\lambda-\lambda_*(d))$. Then $d'\ge d$ and
$\lambda_*(d')=\lambda$, so the stronger tail still meets the requested
confidence and uses the literal desired kick.

Before the last confidence shift, the joint failure is at most
$(200(d+20)+21)\ell^{-d}$. Apply it with $d=D+1$; eventually this is
at most $\ell^{-D}$. Its shell exponent is $K=d+2=D+3$, and its kick
exponent is precisely (4). The entry inequalities, including
$10K+\zeta+2<\lambda$ and
$\zeta+(\lambda-2)/2<\tfrac23(\lambda+4K+1)$, are satisfied.
Finally $2\lambda+4K+1=Q+\lambda$, identifying the normalized ridge with
$\mu$ in (5). No analytic entry certificate is left as a caller's assumption.
$\square$

## 6. Spatial bounds on the trainable tube

### Lemma 19. One shared field/residual event

Lean: [eventually_initializationPostKickTA1InputGoodEvent_failure_le](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickCombinedFieldGoodEvent.lean)
and [initializationPostKickCombinedFieldGoodEvent_bounds](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickCombinedFieldGoodEvent.lean).

**Mathematical statement.**

An event $\mathcal A$ has eventual failure at most $16\ell^{-D}$.
It supplies the initial residual cap, row second/fourth bounds, and anchored
first/matrix field bounds at every site in the prescribed hidden ball and
every unit direction.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [eventually_initializationPostKickTA1InputGoodEvent_failure_le](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickCombinedFieldGoodEvent.lean#L525).

```lean
theorem eventually_initializationPostKickTA1InputGoodEvent_failure_le
    {R D : ℝ} {target : RealTrigPolynomial}
    (hR : 2 ≤ R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
        (initializationPostKickTA1InputGoodEvent R D target n)ᶜ ≤
          16 * logarithmicTailTolerance n D
```

Source: [initializationPostKickCombinedFieldGoodEvent_bounds](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickCombinedFieldGoodEvent.lean#L141).

```lean
theorem initializationPostKickCombinedFieldGoodEvent_bounds
    {n r : ℕ} {radius Tfirst Tmatrix H : ℝ}
    {sample : InitializationCoordinate n r → ℝ}
    (hgood : sample ∈ initializationPostKickCombinedFieldGoodEvent
      n r radius Tfirst Tmatrix H)
    (z u : Fin r → ℝ) (hz : ∑ i, z i ^ 2 ≤ radius ^ 2)
    (hu : ∑ i, u i ^ 2 = 1) :
    |postKickAnchoredResponseProjection
      (decodeInitialization sample).1.outerWeight
      (decodeInitialization sample).1.outerBias z u
      (initializationOutputAmplitudeVector n r sample)| ≤ Tfirst + H ∧
    |postKickAnchoredMatrixFieldQuadratic
      (decodeInitialization sample).1.outerWeight
      (decodeInitialization sample).1.outerBias z u
      (initializationOutputAmplitudeVector n r sample)| ≤ Tmatrix + H
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Conditional on the row environment, each anchored field is a
linear Gaussian amplitude synthesis. The projected row second or fourth
moment bounds its variance. Deterministic site/direction grids and Lipschitz
passoff give the bounds on the whole ball and unit sphere. Intersect them
with the scheduled row, amplitude, and coordinate events to obtain the
regularity event, whose failure ledger is $14\ell^{-D}$. The residual-cap
event costs $2\ell^{-D}$. Their intersection has failure at most sixteen
by the union bound. Membership excludes every violating site/direction,
including sites chosen later by the adapted trajectory. $\square$

### Lemma 20. Jacobian, Hessian and normalized kernel-motion envelopes

Lean: [readableShellSpatialBounds_of_scheduledTA1NetGoodEvent](../MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean)
and [initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_sharpRows](../MMNNTrain/Paper/RegularityBall.lean).

**Mathematical statement.**

On $\mathcal N\cap\mathcal A$, center at $p_0=\vartheta_1$. The scheduled
$J,H_f$ bound the Jacobian energy by $J^2$ and the pointwise network
Hessian by $H_f$ throughout a radius-$\rho$ ball. On its loss-$2E$ portion,
the loss Hessian has bound

$$
H_L=J^2+2\sqrt E\,H_f.
\tag{31}
$$

Normalized kernel motion is bounded by $\mathfrak M(\rho)$ in (33).

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [readableShellSpatialBounds_of_scheduledTA1NetGoodEvent](../MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean#L741).

```lean
theorem readableShellSpatialBounds_of_scheduledTA1NetGoodEvent
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius
      etaKick etaInfinity ballRadius E delta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
    (hHcap : H ≤ 2)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htargetCoeff : target.coefficientSum ≤ (n : ℝ))
    (hetaKickCap : etaKick ≤ 1) (hballRadiusCap : ballRadius ≤ (n : ℝ))
    (hE : 0 ≤ E)
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hnet : sample ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet)
    (hTA1 : sample ∈ initializationPostKickTA1InputGoodEvent rankScale D target n)
    (hmoveBudget : scheduledTA1KernelMotionEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick ballRadius ≤ delta) :
    let r := logarithmicHiddenRank rankScale n
    let J := scheduledTA1JacobianEnvelope target n r D etaKick ballRadius
    let Hf := scheduledTA1NetworkHessianEnvelope target n r D etaKick ballRadius
    ReadableShellSpatialBounds (decodeInitialization sample).1
      ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
      target.eval ballRadius E J (populationLossDirectionalRegularityBound E J Hf) Hf delta
```

Source: [initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_sharpRows](../MMNNTrain/Paper/RegularityBall.lean#L1605).

```lean
theorem initializedPostEntryRegularityBounds_on_trainableBall_of_scheduledNetGoodEvent_of_centerAmplitudeEnergy_sharpRows
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius
      etaKick etaInfinity ballRadius centerAmplitudeEnergy : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick)
    (hballRadius : 0 ≤ ballRadius)
    (hn : 40 ≤ n) (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2)
    (hHcap : H ≤ 2)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htarget : target.coefficientSum ≤ (n : ℝ)) (hetaKickCap : etaKick ≤ 1)
    (hballRadiusCap : ballRadius ≤ (n : ℝ))
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hnet : sample ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet)
    (hgood : sample ∈ initializationPostKickRegularityBallScheduledGoodEvent
      rankScale D n)
    (hr : 0 < logarithmicHiddenRank rankScale n)
    (hcenterAmplitude :
      (∑ k, (((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
        0).outputAmplitude k -
        initializationOutputAmplitudeVector n (logarithmicHiddenRank rankScale n) sample k) ^ 2) ≤
          centerAmplitudeEnergy) :
    ∀ parameters,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
        parameters ≤ ballRadius →
      NetworkJacobianEnergyBound (decodeInitialization sample).1 parameters
        (Real.sqrt (1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ)) ^ 2 +
            (2 * (n : ℝ) / (logarithmicHiddenRank rankScale n : ℝ)) *
              (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy))))) ∧
      PointwiseNetworkHessianBound (decodeInitialization sample).1 parameters
        (2 * Real.sqrt (((2 * (n : ℝ) /
          (logarithmicHiddenRank rankScale n : ℝ)) * ((n : ℝ) + 1))) +
          ((n : ℝ) + 1) *
            (postKickMatrixFieldGaussianGridThreshold n
                (logarithmicHiddenRank rankScale n) D + 1 / (n : ℝ) +
              Real.sqrt ((2 * (n : ℝ) /
                (logarithmicHiddenRank rankScale n : ℝ) ^ 2) *
                (2 * ballRadius ^ 2 + 2 * centerAmplitudeEnergy))))
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Write $a_c$ for the proved center bound on $\|A_1-A_0\|_2^2$.
In the ball, $\|A_p-A_0\|_2^2\le2\rho^2+2a_c$. The row bounds are
$q_2=2n/r$, $q_4=2n/r^2$. Transport the anchored first field by
Cauchy–Schwarz using $q_2$, and the matrix field using $q_4$.
With their scheduled thresholds $F_1,F_2$ and $h=1/n$, the source obtains

$$
\begin{aligned}
J^2&=1+n+2(n+1)\big((F_1+h)^2+q_2(2\rho^2+2a_c)\big),\\
H_f&=2\sqrt{q_2(n+1)}
+(n+1)\big(F_2+h+\sqrt{q_4(2\rho^2+2a_c)}\big).
\end{aligned}
\tag{32}
$$

These expressions follow by differentiating the network's finite sums and
bounding their bilinear terms by the row and field estimates. Full-entry
caps and the ball control all hidden sites used in these expressions.
The geometric prerequisites in the linked theorem are $n\ge40$, coordinate
caps at most two, $r\le2n$, target coefficient sum at most $n$,
$\eta_0\le1$, and $\rho\le n$. The selected schedule eventually supplies
each of them.

Twice differentiating the loss yields
$D^2\mathcal L[v,v]=\|Df[v]\|^2+\langle e,D^2f[v,v]\rangle$.
On $\mathcal L\le2E$, $\|e\|\le2\sqrt E$, proving (31).
For motion the explicit envelope is

$$
\begin{aligned}
d_\rho&=2\sqrt{n/r}\,\rho,\\
L_\rho&=\sqrt{2((F_1+h)^2+q_2(2\rho^2+2a_c))},\\
U_\rho&=\sqrt{q_2}\rho+
 (F_2+h+\sqrt{q_4a_c})\sqrt{2(n+1)\rho^2},\\
\mathfrak M(\rho)&=8d_\rho+4U_\rho(2L_\rho+U_\rho).
\end{aligned}
\tag{33}
$$

Hidden-site change is bounded by $d_\rho$; response-feature change by
$U_\rho$, using the transported matrix field. The identity
$SS^*-TT^*=(S-T)S^*+T(S^*-T^*)$ bounds covariance change by feature
change times the sum of feature norms. Applied to the width-normalized
output and hidden blocks, it gives (33). Thus (31)–(33) construct the
four fields of ReadableShellSpatialBounds, including any motion bound
$\Delta\ge\mathfrak M(\rho)$; that record is not assumed. $\square$

## 7. The deterministic stopped-path argument

Fix one initialized run. Use post-entry notation
$p_t=\vartheta_{t+1}$, $\mathscr L_t=L_{t+1}$, $e_t=e_{p_t}$,
and $\widehat\eta_t=\eta_{t+1}$. When $0<\eta_\infty<\eta_0$, (6) gives

$$
\eta_\infty\le\widehat\eta_t\le2\eta_\infty.
\tag{34}
$$

The large kick precedes post-entry time zero. Put $E=\mathscr L_0$.
If $E\le\varepsilon$, the post-entry hit is already zero; otherwise assume
$E>\varepsilon>0$ and define

$$
c=n\mu,\quad \alpha=\eta_\infty c/2,\quad
N=\left\lceil\frac4{\eta_\infty c}\log\frac{2E}{\varepsilon}\right\rceil_+,
\quad \rho=4\sqrt{\frac{2E}{c}\log\frac{2E}{\varepsilon}}.
\tag{35}
$$

### Lemma 21. The frozen entry filter gives moving-kernel PL

Lean: [populationGradient_pl_of_smoothSpectralLowFilter_and_movingKernel](../MMNNTrain/Model/Operators/PositiveRidgeActualMovingPL.lean).

**Mathematical statement.**

Let $P_0=\chi(\mathsf K_{p_0}/\mu)$, including its nullspace action.
If $\|\mathsf K_p-\mathsf K_{p_0}\|\le\mu/8$ and
$\|P_0e_p\|\le\|e_p\|/8$, then

$$
n\mu\mathcal L(p)\le\|\nabla\mathcal L(p)\|^2.
\tag{36}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [populationGradient_pl_of_smoothSpectralLowFilter_and_movingKernel](../MMNNTrain/Model/Operators/PositiveRidgeActualMovingPL.lean#L396).

```lean
theorem populationGradient_pl_of_smoothSpectralLowFilter_and_movingKernel
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (entry parameters : TrainableParameters n r) (hn : n ≠ 0)
    {mu : ℝ} (hmu : 0 < mu) (chi : ℝ → ℝ)
    (hcut : TeXSmoothSpectralCutoff chi)
    (hmove : ‖normalizedL2TangentOperator fixed parameters -
        normalizedL2TangentOperator fixed entry‖ ≤ mu / 8)
    (hlow : ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu
        (residualL2 fixed parameters target.continuous_eval)‖ ≤
      ‖residualL2 fixed parameters target.continuous_eval‖ / 8) :
    (n : ℝ) * mu * populationLoss fixed parameters target.eval ≤
      trainableNormSq (populationGradient fixed parameters target.eval)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** The finite-rank spectral decomposition and nullspace give

$$
\tfrac32\mu\|e\|^2\le
\langle\mathsf K_{p_0}e,e\rangle+6\mu\|P_0e\|^2.
\tag{37}
$$

At each nonnegative eigenvalue, this is the scalar inequality implied
by the cutoff's four bounds: below one the cutoff is one; from one to
$3/2$ it is at least one half; above $3/2$ the eigenvalue suffices.
Kernel motion costs at most $\mu\|e\|^2/8$, and the filter term costs
at most $6\mu\|e\|^2/64$. Thus
$\langle\mathsf K_pe,e\rangle\ge
(3/2-1/8-6/64)\mu\|e\|^2\ge\mu\|e\|^2/2$.
Use $\|e\|^2=2\mathcal L$ and (12). The filter remains fixed at entry
throughout; only the covariance in its energy comparison moves. $\square$

### Lemma 22. Candidate containment and first-exit Taylor descent

Lean: [ScheduledMMNNRun.postEntryCandidateSegment_center_distance_le](../MMNNTrain/Dynamics/Descent/CandidateSegment.lean)
and [populationLoss_gradientStep_candidateTaylor_of_readableShell_firstExit](../MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean).

**Mathematical statement.**

Suppose $\|p_t-p_0\|\le3\rho/4$, $\mathscr L_t\le E$, and Lemma 20's
spatial estimates hold on the radius-$\rho$, loss-$2E$ tube. If

$$
4\eta_\infty\sqrt E\,J\le\rho/10,\qquad 2\eta_\infty H_L\le1,
\tag{38}
$$

the complete next gradient segment is in that tube, and

$$
\mathscr L_{t+1}\le\mathscr L_t
-\frac{\widehat\eta_t}{2}\|\nabla\mathcal L(p_t)\|^2.
\tag{39}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [ScheduledMMNNRun.postEntryCandidateSegment_center_distance_le](../MMNNTrain/Dynamics/Descent/CandidateSegment.lean#L121).

```lean
theorem ScheduledMMNNRun.postEntryCandidateSegment_center_distance_le {n r : ℕ}
    (run : ScheduledMMNNRun n r) (t : ℕ) (s acceptedRadius stepRadius rho : ℝ)
    (hstepRadius : 0 ≤ stepRadius) (hs : 0 ≤ s) (hsone : s ≤ 1)
    (haccepted : trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ acceptedRadius)
    (hstep : trainableEuclideanDistance (run.postEntryTrajectory t)
      (run.postEntryTrajectory (t + 1)) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ rho) :
    trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryCandidateSegment t s) ≤ rho
```

Source: [populationLoss_gradientStep_candidateTaylor_of_readableShell_firstExit](../MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean#L934).

```lean
theorem populationLoss_gradientStep_candidateTaylor_of_readableShell_firstExit
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target)
    (radius E eta HL : ℝ)
    (hE : 0 < E) (heta : 0 ≤ eta) (hHL : 0 ≤ HL)
    (hstart : populationLoss fixed parameters target ≤ E)
    (hsegment : ∀ u ∈ Icc (-eta) 0,
      trainableEuclideanDistance center
        (parameterPerturb parameters (populationGradient fixed parameters target) u) ≤ radius)
    (hspatialHessian : ∀ p,
      trainableEuclideanDistance center p ≤ radius →
      populationLoss fixed p target ≤ 2 * E →
      ∀ direction,
        |populationLossLineSecondVariationAlong fixed p direction target 0| ≤
          HL * trainableNormSq direction)
    (hstable : eta * HL ≤ 1) :
    (∀ u ∈ Icc (-eta) 0,
      populationLoss fixed
        (parameterPerturb parameters (populationGradient fixed parameters target) u) target ≤ 2 * E) ∧
    populationLoss fixed
      (simultaneousStep parameters (populationGradient fixed parameters target) eta) target ≤
      populationLoss fixed parameters target -
        eta * (1 - HL * eta / 2) *
          trainableNormSq (populationGradient fixed parameters target)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** The Jacobian bound gives
$\|\nabla\mathcal L(p_t)\|^2\le2J^2E$. Equations (34) and (38) bound
the next step by $\rho/10$. A candidate point therefore has distance at
most $3\rho/4+\rho/10<\rho$.

The Hessian estimate requires loss at most $2E$, which has not yet been
proved along this segment. Set
$F(s)=\mathcal L(p_t-s\nabla\mathcal L(p_t))$ for
$0\le s\le\widehat\eta_t$, and $q=\|\nabla\mathcal L(p_t)\|^2$.
On any prefix with $F\le2E$, Taylor gives
$F(s)\le F(0)-sq+s^2H_Lq/2\le F(0)\le E$, since $sH_L\le1$.
If the continuous $F$ first reached $2E$, that prefix estimate would
bound its value there by $E<2E$, a contradiction. Hence the entire
segment has loss at most $2E$. Taylor on that whole segment now gives
$F(\widehat\eta_t)\le F(0)-\widehat\eta_t
(1-H_L\widehat\eta_t/2)q$, which implies (39).
This establishes the loss cap before using the full-segment Taylor
estimate, avoiding a circular Hessian argument. $\square$

### Lemma 23. Descent energy and strict radius reserve

Lean: [ScheduledMMNNRun.postEntryWeightedGradientEnergy_le_of_halfDescent](../MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryPrefix.lean)
and [manuscript_strict_candidate_radius_budget](../MMNNTrain/Dynamics/Descent/CandidateRadiusBudget.lean).

**Mathematical statement.**

If (39) holds through a prefix of length $m$, then

$$
\sum_{t<m}\widehat\eta_t\|\nabla\mathcal L(p_t)\|^2\le2E,\qquad
\|p_m-p_0\|^2\le4E\eta_\infty m.
\tag{40}
$$

If $\eta_\infty c\le1/4$ and $m\le N$, the last quantity is at most
$(3\rho/4)^2$.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [ScheduledMMNNRun.postEntryWeightedGradientEnergy_le_of_halfDescent](../MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryPrefix.lean#L75).

```lean
theorem ScheduledMMNNRun.postEntryWeightedGradientEnergy_le_of_halfDescent
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E : ℝ)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ t < N, run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
      learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    run.postEntryWeightedGradientEnergy N ≤ 2 * E
```

Source: [manuscript_strict_candidate_radius_budget](../MMNNTrain/Dynamics/Descent/CandidateRadiusBudget.lean#L62).

```lean
theorem manuscript_strict_candidate_radius_budget
    {E epsilon etaInfinity nmu : ℝ}
    (hE : 0 < E) (hetaInfinity : 0 < etaInfinity) (hnmu : 0 < nmu)
    (hstep : etaInfinity * nmu ≤ 1 / 4)
    (hlog : 1 / 2 ≤ Real.log (2 * E / epsilon)) :
    4 * E * etaInfinity *
        paperHorizon E epsilon (etaInfinity * nmu / 2) ≤
      (3 * paperStoppedRadius E epsilon nmu / 4) ^ 2
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Sum (39) and use nonnegative terminal loss. Weighted
Cauchy–Schwarz applied to the sum of gradient increments gives

$$
\|p_m-p_0\|^2
\le\left(\sum_{t<m}\widehat\eta_t\right)
   \left(\sum_{t<m}\widehat\eta_t\|\nabla\mathcal L(p_t)\|^2\right)
\le4E\eta_\infty m.
$$

Write $q_*=\log(2E/\varepsilon)>\log2>1/2$.
The natural ceiling obeys $N\le4q_*/(\eta_\infty c)+1$.
Because $2\eta_\infty c\le q_*$,

$$
4E\eta_\infty N
\le16Eq_*/c+4E\eta_\infty
\le18Eq_*/c=(3\rho/4)^2.
$$

The equality follows from $\rho^2=32Eq_*/c$.
The rounding term is therefore genuinely absorbed. $\square$

### Lemma 24. Strong induction closes the accepted tube

Lean: [ScheduledMMNNRun.postEntry_stoppedRegion_of_local_halfDescent](../MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryRegion.lean).

**Mathematical statement.**

If the local implication of Lemma 22 applies whenever
$\|p_t-p_0\|\le3\rho/4$ and $\mathscr L_t\le E$, then these inequalities
hold for all $t\le N$, and (39) holds for all $t<N$.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [ScheduledMMNNRun.postEntry_stoppedRegion_of_local_halfDescent](../MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryRegion.lean#L15).

```lean
theorem ScheduledMMNNRun.postEntry_stoppedRegion_of_local_halfDescent
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E rho : ℝ)
    (hrho : 0 ≤ rho) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ rho ^ 2)
    (hdescent : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace t ≤ E →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    ∀ t ≤ N, trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ rho ∧ run.postEntryLossTrace t ≤ E
```
<!-- END SOURCE STATEMENTS -->

**Proof.** At zero, the distance is zero and loss is $E$. In the strong
induction step all earlier accepted points meet both premises, so Lemma 22
provides their half-descent inequalities. Lemma 23 on that prefix bounds
the next distance by $3\rho/4$. The last descent inequality bounds the next
loss by its predecessor and hence by $E$. This closes both conditions
simultaneously. PL and a prior hitting assertion are not used. $\square$

### Lemma 25. Frozen-filter recurrence and accumulated errors

Lean: [ScheduledMMNNRun.smoothSpectralLowFilter_residual_bound_of_trackedCaps_halfDescent](../MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterTrackedCapsDescentPrefix.lean)
and [ScheduledMMNNRun.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell](../MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean).

**Mathematical statement.**

Assume the preceding tube bounds, $2\eta_\infty J^2\le1$, and normalized
kernel movement at most $\Delta$. For $m\le N$,

$$
\|P_0e_m\|\le\|P_0e_0\|
+4n\Delta m\eta_\infty\sqrt{2E}+2H_f\eta_\infty E.
\tag{41}
$$

Thus $\|P_0e_m\|\le\sqrt\varepsilon/8$ if

$$
\|P_0e_0\|\le\sqrt\varepsilon/16,\quad
4n\Delta N\eta_\infty\sqrt{2E}\le\sqrt\varepsilon/32,\quad
2H_f\eta_\infty E\le\sqrt\varepsilon/32.
\tag{42}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [ScheduledMMNNRun.smoothSpectralLowFilter_residual_bound_of_trackedCaps_halfDescent](../MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterTrackedCapsDescentPrefix.lean#L234).

```lean
theorem ScheduledMMNNRun.smoothSpectralLowFilter_residual_bound_of_trackedCaps_halfDescent
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    {mu : ℝ} (hmu : 0 < mu)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (j : ℕ)
    (hstepNorm : ∀ m < j,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m‖ ≤ 2)
    (E radius acceptedRadius stepRadius centerOutputCap rowEnergy : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k,
      |(run.postEntryTrajectory 0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, run.fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hstepRadius : 0 ≤ stepRadius)
    (haccepted : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory m) ≤ acceptedRadius)
    (hcomplete : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory m)
        (simultaneousStep (run.postEntryTrajectory m)
          (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
          (learningRate run.etaKick run.etaInfinity (m + 1))) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ m < j,
      run.postEntryLossTrace (m + 1) ≤ run.postEntryLossTrace m -
        learningRate run.etaKick run.etaInfinity (m + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) :
    ‖normalizedTangentSmoothSpectralLowFilterCLM run.fixed
        (run.postEntryTrajectory 0) chi mu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory j)‖ ≤
      ‖normalizedTangentSmoothSpectralLowFilterCLM run.fixed
        (run.postEntryTrajectory 0) chi mu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory 0)‖ +
        (∑ m ∈ Finset.range j,
          |learningRate run.etaKick run.etaInfinity (m + 1)| *
            (2 * ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m -
              simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0‖ *
                ‖simultaneousGDResidualL2 run.fixed run.target
                  run.postEntryTrajectory m‖)) +
          2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
            run.etaInfinity * E
```

Source: [ScheduledMMNNRun.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell](../MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean#L1128).

```lean
theorem ScheduledMMNNRun.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu eps E J HL Hf delta : ℝ}
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (hmu : 0 < mu) (heps : 0 < eps) (hthreshold : eps < E)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hsmall : run.etaInfinity * ((n : ℝ) * mu) ≤ 1 / 4)
    (hentry : run.postEntryLossTrace 0 = E)
    (hJ : 0 ≤ J) (hHL : 0 ≤ HL) (hHf : 0 ≤ Hf)
    (hstableLoss : 2 * run.etaInfinity * HL ≤ 1)
    (hstableJacobian : 2 * run.etaInfinity * J ^ 2 ≤ 1)
    (hdelta : delta ≤ mu / 8)
    (hmargin : 4 * run.etaInfinity * Real.sqrt E * J ≤
      paperStoppedRadius E eps ((n : ℝ) * mu) / 10)
    (hentryFilter :
      ‖normalizedTangentSmoothSpectralLowFilter run.fixed
          (run.postEntryTrajectory 0) chi mu
          (residualL2 run.fixed (run.postEntryTrajectory 0)
            run.target.continuous_eval)‖ ≤ Real.sqrt eps / 16)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
          run.etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32)
    (hTaylorBudget :
      2 * Hf * run.etaInfinity * E ≤ Real.sqrt eps / 32)
    (hspatial : ReadableShellSpatialBounds run.fixed
      (run.postEntryTrajectory 0) run.target.eval
      (paperStoppedRadius E eps ((n : ℝ) * mu)) E J HL Hf delta) :
    ((∀ m ≤ paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2),
      run.postEntryLossTrace m ≤ eps ∨
        (n : ℝ) * mu * run.postEntryLossTrace m ≤
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) ∧
      HitsBy run.postEntryLossTrace eps
        (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2))) ∧
      (∀ t < paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2),
        run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
          learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
            trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Taylor expansion of the output along the actual gradient step is

$$
e_{t+1}=(I-\widehat\eta_tT_{p_t})e_t+R_t,\qquad
\|R_t\|\le\tfrac12H_f\widehat\eta_t^2\|\nabla\mathcal L(p_t)\|^2.
$$

Add and subtract $T_{p_0}$. Its filter commutes with it, and its one-step
filtered evolution is a contraction under the tangent step-norm test.
The difference from $T_{p_t}$ costs
$\widehat\eta_tn\Delta\|e_t\|$. Using (34) and
$\|e_t\|\le\sqrt{2E}$, the source's coarse tracked-prefix sum is at
most $4n\Delta m\eta_\infty\sqrt{2E}$.
Also $\widehat\eta_t^2\le2\eta_\infty\widehat\eta_t$, so (40) bounds
the total Taylor charge by $2H_f\eta_\infty E$. Iterate to obtain (41);
the three budgets in (42) sum to $\sqrt\varepsilon/8$.
The output-Hessian estimate applies on complete segments because of
Lemma 22, not just at their endpoints. $\square$

### Lemma 26. Capture and the least-hit geometric prefix

Lean: [ScheduledMMNNRun.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell](../MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean)
and [ScheduledMMNNRun.firstHit_geometric_of_halfDescent_captureOrPL](../MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryPrefix.lean).

**Mathematical statement.**

Assume the hypotheses and budgets of Lemmas 20–25, with
$\Delta\le\mu/8$. There is a least $t_*\le N$ with
$\mathscr L_{t_*}\le\varepsilon$, and

$$
\mathscr L_t>\varepsilon\quad(t<t_*),\qquad
\mathscr L_t\le e^{-\alpha t}E\quad(0\le t\le t_*).
\tag{43}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [ScheduledMMNNRun.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell](../MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean#L1128).

```lean
theorem ScheduledMMNNRun.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu eps E J HL Hf delta : ℝ}
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (hmu : 0 < mu) (heps : 0 < eps) (hthreshold : eps < E)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hsmall : run.etaInfinity * ((n : ℝ) * mu) ≤ 1 / 4)
    (hentry : run.postEntryLossTrace 0 = E)
    (hJ : 0 ≤ J) (hHL : 0 ≤ HL) (hHf : 0 ≤ Hf)
    (hstableLoss : 2 * run.etaInfinity * HL ≤ 1)
    (hstableJacobian : 2 * run.etaInfinity * J ^ 2 ≤ 1)
    (hdelta : delta ≤ mu / 8)
    (hmargin : 4 * run.etaInfinity * Real.sqrt E * J ≤
      paperStoppedRadius E eps ((n : ℝ) * mu) / 10)
    (hentryFilter :
      ‖normalizedTangentSmoothSpectralLowFilter run.fixed
          (run.postEntryTrajectory 0) chi mu
          (residualL2 run.fixed (run.postEntryTrajectory 0)
            run.target.continuous_eval)‖ ≤ Real.sqrt eps / 16)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
          run.etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32)
    (hTaylorBudget :
      2 * Hf * run.etaInfinity * E ≤ Real.sqrt eps / 32)
    (hspatial : ReadableShellSpatialBounds run.fixed
      (run.postEntryTrajectory 0) run.target.eval
      (paperStoppedRadius E eps ((n : ℝ) * mu)) E J HL Hf delta) :
    ((∀ m ≤ paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2),
      run.postEntryLossTrace m ≤ eps ∨
        (n : ℝ) * mu * run.postEntryLossTrace m ≤
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) ∧
      HitsBy run.postEntryLossTrace eps
        (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2))) ∧
      (∀ t < paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2),
        run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
          learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
            trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
```

Source: [ScheduledMMNNRun.firstHit_geometric_of_halfDescent_captureOrPL](../MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryPrefix.lean#L289).

```lean
theorem ScheduledMMNNRun.firstHit_geometric_of_halfDescent_captureOrPL
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (nmu epsilon : ℝ)
    (hInfinity : 0 < run.etaInfinity) (hKick : run.etaInfinity < run.etaKick)
    (hnmu : 0 ≤ nmu) (hrate : run.etaInfinity * nmu / 2 ≤ 1)
    (hdescent : ∀ t < N,
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hchoice : ∀ t ≤ N, run.postEntryLossTrace t ≤ epsilon ∨
      nmu * run.postEntryLossTrace t ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hhit : HitsBy run.postEntryLossTrace epsilon N) :
    ∃ tau : ℕ, tau ≤ N ∧ run.postEntryLossTrace tau ≤ epsilon ∧
      (∀ t < tau, epsilon < run.postEntryLossTrace t) ∧
      (∀ t ≤ tau, run.postEntryLossTrace t ≤
        Real.exp (-(run.etaInfinity * nmu / 2) * (t : ℝ)) * run.postEntryLossTrace 0)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Lemma 24 closes tube containment and descent. Lemma 25 gives
the filter bound through $N$. Above threshold,
$\|e_t\|^2=2\mathscr L_t>2\varepsilon$, so
$\|P_0e_t\|\le\sqrt\varepsilon/8\le\|e_t\|/8$.
Lemma 21 supplies $c\mathscr L_t\le\|\nabla\mathcal L(p_t)\|^2$.
Equations (34) and (39) give
$\mathscr L_{t+1}\le(1-\alpha)\mathscr L_t$ there.

If no hit occurred through $N$, iteration and $1-\alpha\le e^{-\alpha}$
would give $\mathscr L_N\le e^{-\alpha N}E$; the factor $1-\alpha$
is nonnegative because $\eta_\infty c\le1/4$.
Equation (35) gives $\alpha N\ge2\log(2E/\varepsilon)$ and hence
$\mathscr L_N\le\varepsilon^2/(4E)<\varepsilon$, a contradiction.
Choose the least natural number in the now nonempty hit set.
Every earlier loss is above threshold, so contraction iteration remains
valid through the step reaching it, giving (43). No later PL or
geometric bound is asserted. $\square$

## 8. Discharging every numerical premise with one schedule

### Lemma 27. Compatible exponent ledger

Lean: [actualSmoothEntryExponents_selectedCaptureLedger](../MMNNTrain/Dynamics/Schedules/ExponentLedger.lean).

**Mathematical statement.**

The entry exponents (4) are the capture ledger's choices with slack $1/4$ and

$$
K_{\rm eff}=\tfrac23(Q-\tfrac14)-\zeta\ge0,\quad
K_{\rm tgt}=\lambda-\zeta-\tfrac14\ge0,\quad K_{\rm anc}=\lambda.
\tag{44}
$$

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [actualSmoothEntryExponents_selectedCaptureLedger](../MMNNTrain/Dynamics/Schedules/ExponentLedger.lean#L101).

```lean
theorem actualSmoothEntryExponents_selectedCaptureLedger
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta) :
    let K := (D + 1) + 2
    let lambda := 20 * K + 6 * zeta + 10 * (D + 1) + 100
    let Q := lambda + 4 * K + 1
    let Keff := (2 / 3 : ℝ) * (Q - 1 / 4) - zeta
    let Ktgt := lambda - zeta - 1 / 4
    0 ≤ K ∧ 0 ≤ Keff ∧ 0 ≤ Ktgt ∧
      selectedQExponent zeta Keff (1 / 4) = Q ∧
      selectedLambdaExponent zeta Ktgt K (1 / 4) = lambda ∧
      selectedAnchorExponent lambda = lambda ∧
      2 ≤ selectedRankExponent lambda Q lambda zeta (1 / 4) ∧
      selectedStepExponent lambda (1 / 4) = 2 * lambda + 1 / 4 ∧
      selectedTimeExponent lambda Q lambda (1 / 4) = 3 * lambda + Q + 1 / 2
```
<!-- END SOURCE STATEMENTS -->

**Proof.** The ledger's formula
$\tfrac32(\zeta+K_{\rm eff})+1/4$ becomes $Q$.
Its kick formula is
$\max(\zeta+K_{\rm tgt}+1/4,\,2K+1/2+1/4)$.
The first entry equals $\lambda$ and exceeds the second by (4).
Since $\lambda\ge1$, the anchor $\max(1,\lambda)$ is $\lambda$.
The rank formula $4K_{\rm anc}+3Q+3\lambda+\zeta+1/4$ becomes $R$.
The step and time formulas become $M_\eta$ and $M_T$.
Nonnegativity in (44), positivity of the exponents, and $R\ge2$ follow
from $D,\zeta>0$. $\square$

### Lemma 28. Step, kernel-drift and source-horizon budgets

Lean: [eventually_initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_selectedTA1NetSchedule](../MMNNTrain/Initialization/Trajectory/InitializationSelectedTA1ScheduledCapture.lean),
[eventually_selectedTA1KernelMotionEnvelope_captureBudgets](../MMNNTrain/Initialization/Trajectory/InitializationTA1SpatialEnvelopeCaptureBudget.lean),
and [eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry](../MMNNTrain/Initialization/Trajectory/InitializationSelectedTA1ScheduledCapture.lean).

**Mathematical statement.**

For each fixed normalized target, every scalar hypothesis of Lemma 26 is
eventually satisfied uniformly for $\varepsilon<E\le2$, on
$\mathcal N\cap\mathcal A$ with (30). Moreover $N+1\le H$.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [eventually_initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_selectedTA1NetSchedule](../MMNNTrain/Initialization/Trajectory/InitializationSelectedTA1ScheduledCapture.lean#L419).

```lean
theorem eventually_initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_selectedTA1NetSchedule
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdeltaExp : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      ∀ E, selectedTA1CaptureEpsilon n zeta < E → E ≤ energyCap →
        ∀ data : SelectedTA1ScheduledNetCaptureData target n zeta Keff Ktgt Ksh
          deltaExp Dfield E,
          ((∀ m ≤ paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp * ((n : ℝ) *
                selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2),
            initializedMMNNPostEntryLoss target
                (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m ≤
                selectedTA1CaptureEpsilon n zeta ∨
              (n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp *
                initializedMMNNPostEntryLoss target
                  (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                  (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m ≤
                initializedMMNNPostEntryGradientSq target
                  (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                  (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample m) ∧
          (HitsBy
            (initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample)
            (selectedTA1CaptureEpsilon n zeta)
            (paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp * ((n : ℝ) *
                selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2)) ∧
          selectedTA1ScheduledPrefixScalarMargins target n zeta Keff Ktgt Ksh
            deltaExp Dfield E)) ∧
          (∃ tau : ℕ,
            tau ≤ paperHorizon E (selectedTA1CaptureEpsilon n zeta)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp *
                ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2) ∧
            initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample tau ≤
                selectedTA1CaptureEpsilon n zeta ∧
            (∀ t < tau, selectedTA1CaptureEpsilon n zeta <
              initializedMMNNPostEntryLoss target
                (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
                (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample t) ∧
            (∀ t ≤ tau, initializedMMNNPostEntryLoss target
              (selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp)
              (selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp) data.sample t ≤
                Real.exp (-(selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp *
                  ((n : ℝ) * selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2) *
                    (t : ℝ)) * E))
```

Source: [eventually_selectedTA1KernelMotionEnvelope_captureBudgets](../MMNNTrain/Initialization/Trajectory/InitializationTA1SpatialEnvelopeCaptureBudget.lean#L24).

```lean
theorem eventually_selectedTA1KernelMotionEnvelope_captureBudgets
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdeltaExp : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let Q := selectedQExponent zeta Keff deltaExp
      let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
      let Kanc := selectedAnchorExponent lambda
      let R := selectedRankExponent Kanc Q lambda zeta deltaExp
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let epsilon := logarithmicTailTolerance n zeta
      let mu := ell ^ (-(Q + lambda))
      ∀ E, epsilon < E → E ≤ energyCap →
        ∀ etaInfinity, 0 < etaInfinity →
          etaInfinity * ((n : ℝ) * mu) ≤ 1 / 4 →
            let decayTolerance := mu * Real.sqrt epsilon /
              (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon))
            let delta := min (mu / 8) decayTolerance
            0 ≤ delta ∧
              delta ≤ mu / 8 ∧
              delta ≤ decayTolerance ∧
              4 * ((n : ℝ) * delta) *
                (paperHorizon E epsilon (etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
                  etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt epsilon / 32 ∧
              scheduledTA1KernelMotionEnvelope target n r Dfield
                (etaKick n r (ell ^ lambda))
                (paperStoppedRadius E epsilon ((n : ℝ) * mu)) ≤ delta
```

Source: [eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry](../MMNNTrain/Initialization/Trajectory/InitializationSelectedTA1ScheduledCapture.lean#L1363).

```lean
theorem eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdelta : 0 < deltaExp) (hDfield : 0 < Dfield)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let R := selectedTA1CaptureRankScale zeta Keff Ktgt Ksh deltaExp
      let r := logarithmicHiddenRank R n
      let B := fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n Dfield)
      let W := fullEntryGaussianOuterThreshold n r (logarithmicTailTolerance n Dfield)
      let kick := selectedTA1CaptureKick n zeta Keff Ktgt Ksh deltaExp
      let late := selectedTA1CaptureEtaInfinity n zeta Ktgt Ksh deltaExp
      ∀ (d L netN : ℕ) (radius step accuracy : ℝ) (chi : ℝ → ℝ),
        TeXSmoothSpectralCutoff chi →
        ∀ z : InitializationCoordinate n r → ℝ,
          z ∈ initializationPostKickAnalyticCurveNetGoodEvent
            n r d L netN B B W B radius step accuracy →
          z ∈ initializationPostKickTA1InputGoodEvent R Dfield target n →
          ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
            ((initializedPopulationGradientRun target kick late z).postEntryTrajectory 0)
            chi (selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp)
            (residualL2 (decodeInitialization z).1
              ((initializedPopulationGradientRun target kick late z).postEntryTrajectory 0)
              target.continuous_eval)‖ ≤
              Real.sqrt (selectedTA1CaptureEpsilon n zeta) / 32 →
          initializedMMNNPostEntryLoss target kick late z 0 ≤ 2 →
          let loss := initializedMMNNPostEntryLoss target kick late z
          let epsilon := selectedTA1CaptureEpsilon n zeta
          let rate := late * ((n : ℝ) *
            selectedTA1CaptureMu n zeta Keff Ktgt Ksh deltaExp) / 2
          ∃ tau : ℕ,
            tau ≤ paperHorizon (loss 0) epsilon rate ∧
            tau + 1 ≤ logarithmicHorizon n (selectedTimeExponent
              (selectedTA1CaptureKanc zeta Ktgt Ksh deltaExp)
              (selectedQExponent zeta Keff deltaExp)
              (selectedTA1CaptureLambda zeta Ktgt Ksh deltaExp) deltaExp) ∧
            loss tau ≤ epsilon ∧
            (∀ t < tau, epsilon < loss t) ∧
            (∀ t ≤ tau, loss t ≤ Real.exp (-rate * (t : ℝ)) * loss 0)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** The scheduled estimates from (32) are

$$
\begin{aligned}
J&\le C_J\sqrt n\,\ell^\lambda\sqrt{\log\ell},
&C_J&=1000(D+20),\\
H_f&\le8n,\\
H_L&\le C_Ln\ell^{2\lambda}\log\ell,
&C_L&=10^6(D+20)^2+16\sqrt2.
\end{aligned}
\tag{45}
$$

Since $M_\eta=2\lambda+1/4$, both
$2\eta_\infty H_L$ and $2\eta_\infty J^2$ are bounded by constants times
$\ell^{-1/4}\log\ell\to0$. The Taylor budget
$2\eta_\infty EH_f=O(\ell^{-2\lambda-1/4})$ is eventually at most
$\ell^{-\zeta/2}/32$. Dividing the candidate margin
$4\eta_\infty\sqrt E\,J$ by the radius in (35) leaves a fixed logarithmic
power times $n^{-1/2}$, which tends to zero. Also
$\eta_\infty c=\ell^{-(M_\eta+Q+\lambda)}\to0$ and
$\eta_\infty<\eta_0$ eventually.

For motion one needs more than the pointwise $\mu/8$ test. Choose

$$
\Delta=\min\left(\mu/8,\
\frac{\mu\sqrt\varepsilon}
 {1024\sqrt{2E}\log(2E/\varepsilon)}\right).
\tag{46}
$$

Here is the exponent calculation for the explicit (33), carried out in
[InitializationTA1SpatialEnvelopeSchedule.lean](../MMNNTrain/Initialization/Trajectory/InitializationTA1SpatialEnvelopeSchedule.lean).
Put $s=Q+\lambda$, $h=\log\ell$ and
$b=\mu\sqrt\varepsilon/(1024\sqrt{2E}\log(2E/\varepsilon))$.
The residual/amplitude and field estimates give fixed constants, independent
of $n$ and of $\varepsilon<E\le2$, for which

$$
\mathfrak M(\rho)^2\le C_{\rm env}\ell^{4\lambda+s-R}h^5,\qquad
b^2\ge\frac{\ell^{-(2s+\zeta)}}{C_{\rm target}h^2}.
\tag{47}
$$

The displacement estimate entering the first inequality is
$O(\ell^{s-R}h)$ for its squared hidden-site radius; the fourth power of
the response envelope costs $\ell^{4\lambda}h^4$, producing precisely
the exponent and $h^5$ in (47).
Now $R=4\lambda+3s+\zeta+1/4$, so

$$
\frac{\mathfrak M(\rho)^2}{b^2}
\le C_{\rm env}C_{\rm target}\ell^{-1/4}h^7\longrightarrow0.
$$

Thus $\mathfrak M(\rho)\le b$ eventually. The same estimates fit the
other allowance $\mu/8$; alternatively, uniformly on this energy interval,
$b/\mu\le1/(1024\sqrt2\log2)<1/8$ because $E>\varepsilon$.
Therefore $\mathfrak M(\rho)\le\Delta$. The rank choice has now
discharged the actual motion expression rather than an unspecified
Lipschitz constant.

To handle drift, write $q_*=\log(2E/\varepsilon)$ and
$a_*=\eta_\infty c\le1/4<q_*/2$. The ceiling gives
$\eta_\infty N\le(4q_*+a_*)/c$. By (46),

$$
4n\Delta\eta_\infty N\sqrt{2E}
\le\frac{\sqrt\varepsilon}{256q_*}(4q_*+a_*)
\le\sqrt\varepsilon/32.
$$

The entry estimate in (30) is stronger than the first budget in (42).
Equations (45)–(47), Lemma 20, and the eventual geometric entry caps
thus construct all fields of the selected capture data.

Finally $E\le2$ gives
$N=O(\ell^{3\lambda+Q+1/4}\log\ell)$, while
$H=\lfloor\ell^{3\lambda+Q+1/2}\rfloor$ eventually exceeds $N+1$,
including its rounding and source-index reserve. If $E\le\varepsilon$,
choose the immediate hit $t_*=0$ with the same reserve at energy cap two.
Intersect all the finitely many eventual assertions. Their threshold may
depend on the fixed target, but all exponents are still (4). $\square$

## 9. Measurability, probabilities and completion

### Lemma 29. The common event has the nineteen-unit failure charge

Lean: [eventually_measureReal_actualRun_selectedCaptureCommonEvent_lower](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean)
and [eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean).

**Mathematical statement.**

The post-entry event containing the entry cap, least hit, geometric prefix,
and source-horizon reserve has eventual probability at least $1-19\ell^{-D}$.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [eventually_measureReal_actualRun_selectedCaptureCommonEvent_lower](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean#L1966).

```lean
theorem eventually_measureReal_actualRun_selectedCaptureCommonEvent_lower
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let confidence : ℝ := D + 1
    let K : ℝ := confidence + 2
    let lambda : ℝ := 20 * K + 6 * zeta + 10 * confidence + 100
    let Q : ℝ := lambda + 4 * K + 1
    let R : ℝ := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(Q + lambda))
      let etaInfinity := MMNNTrain.etaInfinity n Mη
      let δ := logarithmicTailTolerance n D
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B B W B target scale
      let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
      let net : Set (InitializationCoordinate n r → ℝ) :=
        initializationPostKickAnalyticCurveNetGoodEvent n r d L (n ^ 25 - 1)
          B B W B radius step (postKickMixedRenewalHoeffdingAccuracy n)
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        1 - (18 * logarithmicTailTolerance n D +
          Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))) ≤
          μ.real {z : InitializationCoordinate n r → ℝ |
            z ∈ net ∧
            z ∈ initializationPostKickTA1InputGoodEvent R D target n ∧
            ‖normalizedTangentSmoothSpectralLowFilter
              (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
              ((initializedPopulationGradientRun target
                (etaKick n r scale) etaInfinity z).postEntryTrajectory 0) chi rho
              (residualL2
                (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
                ((initializedPopulationGradientRun target
                  (etaKick n r scale) etaInfinity z).postEntryTrajectory 0)
                target.continuous_eval)‖ ≤
                Real.sqrt (logarithmicTailTolerance n zeta) / 32 ∧
              initializedMMNNPostEntryLoss target (etaKick n r scale) etaInfinity z 0 ≤ 2}
```

Source: [eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate](../MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean#L2249).

```lean
theorem eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let K : ℝ := (D + 1) + 2
    let lambda : ℝ := 20 * K + 6 * zeta + 10 * (D + 1) + 100
    let Q : ℝ := lambda + 4 * K + 1
    let R : ℝ := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    let MT := selectedTimeExponent lambda Q lambda (1 / 4)
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let kick := etaKick n r ((Real.log (n : ℝ)) ^ lambda)
      let late := MMNNTrain.etaInfinity n Mη
      1 - 19 * logarithmicTailTolerance n D ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | let loss := initializedMMNNPostEntryLoss target kick late z
            let epsilon := logarithmicTailTolerance n zeta
            let rate := late * ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 2
            loss 0 ≤ 2 ∧ ∃ tau : ℕ,
              tau ≤ paperHorizon (loss 0) epsilon rate ∧
              tau + 1 ≤ logarithmicHorizon n MT ∧ loss tau ≤ epsilon ∧
              (∀ t < tau, epsilon < loss t) ∧
              (∀ t ≤ tau, loss t ≤ Real.exp (-rate * (t : ℝ)) * loss 0)}
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Intersect $\mathcal E,\mathcal N,\mathcal A$. Their failure
charges are respectively $\ell^{-D}$,
$\ell^{-D}+e^{-n^{1/5}/4}$, and $16\ell^{-D}$. The intersection has
probability at least $1-18\ell^{-D}-e^{-n^{1/5}/4}$, without independence
between those events.

Choose the concrete cutoff $\chi(t)=\min(1,\max(0,2-t))$.
Elementary order comparisons verify its four required inequalities.
Despite the source name TeXSmoothSpectralCutoff, no differentiability is
part of this contract. Apply Lemmas 26 and 28 pointwise to every sample
in the intersection, including the immediate-hit case. Measure monotonicity
transfers the common-event bound to the resulting actual least-hit event.

For fixed $D>0$, $e^{-n^{1/5}/4}\le\ell^{-D}$ eventually, since
$D\log\log n\le n^{1/5}/4$ eventually. Thus the final charge is nineteen.
$\square$

### Lemma 30. The complete headline event is measurable

Lean: [continuous_initializedPopulationGradientRun_lossTrace](../MMNNTrain/Dynamics/StoppedPath/InitializedRunScalarContinuity.lean)
and [measurableSet_sourceFiniteWidthFirstHittingEvent](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean).

**Mathematical statement.**

For fixed width, rank, rates, tolerance, target and horizon, the event
defined by $L_1\le2$ and (7)–(9) is measurable.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [continuous_initializedPopulationGradientRun_lossTrace](../MMNNTrain/Dynamics/StoppedPath/InitializedRunScalarContinuity.lean#L113).

```lean
theorem continuous_initializedPopulationGradientRun_lossTrace {n r : ℕ}
    (target : RealTrigPolynomial) (kick late : ℝ) (m : ℕ) :
    Continuous (fun z : InitializationCoordinate n r → ℝ ↦
      (initializedPopulationGradientRun target kick late z).lossTrace m)
```

Source: [measurableSet_sourceFiniteWidthFirstHittingEvent](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean#L47).

```lean
theorem measurableSet_sourceFiniteWidthFirstHittingEvent {n r : ℕ}
    (target : RealTrigPolynomial) (kick late mu epsilon : ℝ) (horizon : ℕ) :
    MeasurableSet (sourceFiniteWidthFirstHittingEvent (n := n) (r := r)
      target kick late mu epsilon horizon)
```
<!-- END SOURCE STATEMENTS -->

**Proof.** Decoding is continuous. Compact-source domination gives continuous
dependence of the network, its coordinate gradient integrals, and its loss
on fixed/trainable parameters. Induct on (3), retaining fixed coordinates
alongside the trainable vector, to obtain continuity of every finite-time
iterate and scalar loss $L_m$.

For a fixed integer $\tau$, each loss or geometric comparison defines a
measurable set. The expression in (9) is measurable because logarithm is
Borel measurable and natural ceiling is measurable. Intersect the comparisons
over the countable $m$, imposing the fixed conditions $1\le m<\tau$ and
$1\le m\le\tau$. Intersect with the ceiling comparison and
$1\le\tau\le H$; if the latter fails the set is empty. Union these sets
over $\tau\in\mathbb N$ and intersect with $L_1\le2$.
Countable unions and intersections preserve measurability.
Neither continuity of ceiling nor prior measurability of a selected
least-hit function is required. $\square$

### Lemma 31. Post-entry to source indexing

Lean: [mem_sourceFiniteWidthFirstHittingEvent_of_postEntry](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean).

**Mathematical statement.**

The post-entry conclusions imply (7)–(9) in source indices.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [mem_sourceFiniteWidthFirstHittingEvent_of_postEntry](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean#L117).

```lean
theorem mem_sourceFiniteWidthFirstHittingEvent_of_postEntry
    {n r : ℕ} (target : RealTrigPolynomial) (kick late mu epsilon : ℝ)
    (horizon : ℕ) (z : InitializationCoordinate n r → ℝ)
    (hentry : initializedMMNNPostEntryLoss target kick late z 0 ≤ 2)
    (h : ∃ tau : ℕ,
      tau ≤ paperHorizon (initializedMMNNPostEntryLoss target kick late z 0) epsilon
        (late * ((n : ℝ) * mu) / 2) ∧
      tau + 1 ≤ horizon ∧
      initializedMMNNPostEntryLoss target kick late z tau ≤ epsilon ∧
      (∀ t < tau, epsilon < initializedMMNNPostEntryLoss target kick late z t) ∧
      (∀ t ≤ tau, initializedMMNNPostEntryLoss target kick late z t ≤
        Real.exp (-(late * ((n : ℝ) * mu) / 2) * (t : ℝ)) *
          initializedMMNNPostEntryLoss target kick late z 0)) :
    z ∈ sourceFiniteWidthFirstHittingEvent target kick late mu epsilon horizon
```
<!-- END SOURCE STATEMENTS -->

**Proof.** By definition $\mathscr L_t=L_{t+1}$. Set $\tau=t_*+1$.
The reserve gives $\tau\le H$. For $1\le m<\tau$,
the natural-number identity $(m-1)+1=m$ converts the before-hit inequality
to $L_m>\varepsilon$. The same identity converts (43) into (8).
The post-entry horizon at rate $\alpha=\eta_\infty n\mu/2$ is
$\lceil(2/\alpha)\log(2E/\varepsilon)\rceil_+$.
Use $E=L_1$ and add one to obtain (9). For $t_*=0$, the source hit
is one and the before-hit condition is vacuous. $\square$

### Theorem 32. Completion of the main theorem

Lean: [eventually_measureReal_sourceFiniteWidthFirstHittingEvent](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean)
and [finiteWidthFirstHitting](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean).

**Mathematical statement.**

The complete probability and quantifier assertion of Theorem 1 holds.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statements (proof bodies omitted).**

Source: [eventually_measureReal_sourceFiniteWidthFirstHittingEvent](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean#L159).

```lean
theorem eventually_measureReal_sourceFiniteWidthFirstHittingEvent
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    let K : ℝ := (D + 1) + 2
    let lambda : ℝ := 20 * K + 6 * zeta + 10 * (D + 1) + 100
    let Q : ℝ := lambda + 4 * K + 1
    let R : ℝ := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    let MT := selectedTimeExponent lambda Q lambda (1 / 4)
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let kick := etaKick n r ((Real.log (n : ℝ)) ^ lambda)
      let late := MMNNTrain.etaInfinity n Mη
      let mu := (Real.log (n : ℝ)) ^ (-(Q + lambda))
      1 - 19 * logarithmicTailTolerance n D ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (sourceFiniteWidthFirstHittingEvent target kick late mu
            (logarithmicTailTolerance n zeta) (logarithmicHorizon n MT))
```

Source: [finiteWidthFirstHitting](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean#L190).

```lean
theorem finiteWidthFirstHitting
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta) :
    let K : ℝ := (D + 1) + 2
    let lambda : ℝ := 20 * K + 6 * zeta + 10 * (D + 1) + 100
    let Q : ℝ := lambda + 4 * K + 1
    let R : ℝ := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    let MT := selectedTimeExponent lambda Q lambda (1 / 4)
    0 < Q ∧ 0 < lambda ∧ 0 < R ∧ 0 < Mη ∧ 0 < MT ∧
    ∀ target : RealTrigPolynomial, populationNormSq target.eval = 1 →
      ∃ n0 : ℕ, 2 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
        let r := logarithmicHiddenRank R n
        let kick := etaKick n r ((Real.log (n : ℝ)) ^ lambda)
        let late := MMNNTrain.etaInfinity n Mη
        let mu := (Real.log (n : ℝ)) ^ (-(Q + lambda))
        1 - 19 * logarithmicTailTolerance n D ≤
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            (sourceFiniteWidthFirstHittingEvent target kick late mu
              (logarithmicTailTolerance n zeta) (logarithmicHorizon n MT))
```
<!-- END SOURCE STATEMENTS -->

**Proof.** First fix the exponents (4) using Lemma 27. Only after this
choice fix a normalized real trigonometric target. Intersect the eventual
sets in the initialization, analytic, spatial, and schedule estimates.
On their common event Lemmas 26 and 28 give the actual least-hit conclusion.
Lemma 31 includes that event in the source-index event of Lemma 30.
Probability monotonicity and Lemma 29 give its eventual lower bound
$1-19\ell^{-D}$.

An eventual assertion at $+\infty$ on natural widths means it holds at every
width beyond some threshold. Intersect with $n\ge2$ and extract such an
$n_0$. This extraction happens after fixing the target, so $n_0$ may depend
on it. The exponents were chosen before that target and depend only on
$D,\zeta$. This proves the required quantifier order and Theorem 1.
$\square$

### Corollary 33. Literal finite minimum

Lean: [sourceFiniteWidthLossMinimum_le_of_mem](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean).

**Mathematical statement.**

On Theorem 1's event, $\min\{L_m:0\le m\le H\}\le\varepsilon$.

<!-- BEGIN SOURCE STATEMENTS -->
**Complete supporting Lean statement (proof bodies omitted).**

Source: [sourceFiniteWidthLossMinimum_le_of_mem](../MMNNTrain/Paper/FiniteWidthFirstHitting.lean#L102).

```lean
theorem sourceFiniteWidthLossMinimum_le_of_mem {n r : ℕ}
    (target : RealTrigPolynomial) (kick late mu epsilon : ℝ) (horizon : ℕ)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ sourceFiniteWidthFirstHittingEvent target kick late mu epsilon horizon) :
    sourceFiniteWidthLossMinimum target kick late horizon z ≤ epsilon
```
<!-- END SOURCE STATEMENTS -->

**Proof.** The finite set is nonempty because it contains $L_0$.
The hit index $\tau\le H$ contributes one of its values, so its minimum is
at most $L_\tau\le\varepsilon$. No terminal-loss assertion at $H$ or
post-hit geometric bound is needed. $\square$

## 10. Exact proof boundary

The proof uses the prescribed finite product law, the actual simultaneous
population gradient, and a shared initialization event. The parametrix is
constructed on $\operatorname{span}\{1,g\}$, including the constant target
case and endpoint boundary layer. Adapted curves are controlled by deterministic
nets rather than renewed independence. Radius and loss induction precede PL;
the frozen entry filter is transported by an exact residual recurrence.
Kernel motion is checked against both a pointwise allowance and accumulated
drift, not just $\mu/8$.

ReadableShellSpatialBounds and selected capture records package intermediate
inequalities. Lemmas 20 and 28 construct them from events and schedules;
they are not hypotheses of finiteWidthFirstHitting. This paper does not
assert convergence for every initialization, decay after the least hit,
a target-uniform width threshold, or a new successful Lean build.
Those would be assertions beyond the linked endpoint theorem.
