# Mathematical statements and Lean entry points

This index writes out the mathematical statements from the original manuscript
`MMNN_GD.tex` (preserved in Git history at commit `005bade`) and names
actual Lean declarations and their owning files. A matching label or filename
is not evidence of mathematical equivalence. **Complete main theorem** means
the entire quantified conclusion is proved; **supporting estimate** means the
listed declaration establishes only the indicated step, possibly with explicit
hypotheses. The individual intermediate statements are not all independently
packaged as exact copies of the manuscript statements.

Import the finished main theorem with `import MMNNTrain.Paper.FiniteWidthFirstHitting`,
or import the project umbrella `MMNNTrain`.

## Main theorem correspondence

Notation for the main theorem: $\varepsilon=(\log n)^{-\zeta}$,
$\Lambda=(\log n)^\lambda$, $q=(\log n)^{-Q}$, $\mu=q/\Lambda$,
$r=\lceil(\log n)^R\rceil$, $\eta_0=\sqrt r\Lambda/n$, and
$\eta_\infty=1/(n(\log n)^{M_\eta})$.
With $d\nu=\frac12\,dx$ on $[-1,1]$, the Lean loss is
$\mathcal L(\vartheta)=\frac12\int(f_\vartheta(x)-g(x))^2\,d\nu(x)
=\frac14\int_{-1}^1(f_\vartheta(x)-g(x))^2\,dx$.
The target is a fixed real trigonometric
polynomial with unit norm for this normalized source measure.
The actual updates are $\vartheta_{m+1}=\vartheta_m-
\eta_m\nabla\mathcal L(\vartheta_m)$; there is no new sampling between updates.
Here $\gamma_{\mathrm{lr}}=\eta_\infty/\eta_0$ and
$\eta_m=\eta_\infty+(\eta_0-\eta_\infty)\gamma_{\mathrm{lr}}^m$,
so the first rate is exactly $\eta_0$. This is
`learningRate_eq_scheduleParameters` in `ScheduleParameters.lean`.

The network in that statement is explicitly

$$
s_j(x)=\sin(w_jx+b_j),\qquad
\Theta_i(x)=c_i+\sum_{j=1}^n a_{ij}s_j(x),\qquad
f_\vartheta(x)=C+\sum_{k=1}^n A_k\sin(B_k+W_k\cdot\Theta(x)).
$$

The fixed variables are $w,b,W,B$; the simultaneous GD variables are
$\vartheta=(C,A,c,a)$. All initialization coordinates are independent:
$w_j,b_j$ are uniform on $[-1,1]$, $B_k$ is uniform on $[-\pi,\pi]$,
$W_{ki}$ is centered Gaussian with variance $1/(3r)$, and each coordinate
of $(C,A,c,a)$ is centered Gaussian with variance $1/(3n)$.
These are the definitions `network` in `Architecture.lean` and
`initializationProbabilitySpace` in `Initialization.lean`, not abstract
replacement assumptions for the final theorem.

For a source-audited dependency blueprint and a two-column mathematical proof
with complete Lean theorem statements, see [PROOF_BLUEPRINT.md](blueprint/PROOF_BLUEPRINT.md).

For every $D,\zeta>0$, choose positive exponents before choosing the target.
For every unit-norm real trigonometric polynomial target, all sufficiently large
widths have initialization probability at least $1-19(\log n)^{-D}$ of a single
measurable event with entry loss $E\le2$, a least source hit $\tau\ge1$ by
$\lfloor(\log n)^{M_T}\rfloor$, the finite-minimum bound, geometric decay
through that hit, and the explicit ceiling bound. These are conclusions about
the actual recursive simultaneous GD run, not input assumptions.

| Mathematical conclusion | Lean declaration | File |
| --- | --- | --- |
| Positive target-independent exponents, target-dependent width threshold, and common-event probability | `finiteWidthFirstHitting` | [FiniteWidthFirstHitting.lean](MMNNTrain/Paper/FiniteWidthFirstHitting.lean) |
| The event contains the loss cap, least hit, pre-hit decay, and explicit hitting-time bound | `sourceFiniteWidthFirstHittingEvent` | [FiniteWidthFirstHitting.lean](MMNNTrain/Paper/FiniteWidthFirstHitting.lean) |
| Minimum of losses from source index zero through the horizon is at most epsilon | `sourceFiniteWidthLossMinimum_le_of_mem` | [FiniteWidthFirstHitting.lean](MMNNTrain/Paper/FiniteWidthFirstHitting.lean) |
| The entire probability event is measurable | `measurableSet_sourceFiniteWidthFirstHittingEvent` | [FiniteWidthFirstHitting.lean](MMNNTrain/Paper/FiniteWidthFirstHitting.lean) |
| Probability estimate for least-hit geometry under the actual initialization | `eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate` | [InitializationPostKickExactKickPhysicalShell.lean](MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean) |

The main proof uses sufficient, sometimes larger, exponent choices. It does not
claim that its explicit choices coincide with the manuscript's minimal scalar
checklist. General support modules are not automatically exact counterparts of
the manuscript's sharp constants or every auxiliary conclusion.

## Statement-by-statement manuscript index

The statements below retain the manuscript's notation and hypotheses. Their
cross-references identify definitions in the manuscript, not proof equivalence.
Only declarations explicitly marked complete are asserted to give a full
paper-facing result. All other correspondences are navigation to supporting
proof steps; extra hypotheses must be inspected in the linked source.

### 1. Finite-width first hitting

Mathematical statement:

For every $\zeta,D>0$, there are positive exponents
$Q,\lambda,R,M_\eta,M_T$, depending only on $\zeta,D$, and a threshold
$n_0=n_0(g,\zeta,D)$ such that the following holds. For every integer
$n\ge n_0$, use the network, initialization, and exact simultaneous
gradient descent in (eq: model introduction)--(eq: gd),
with (eq: hyperparameters introduction) and
(eq: learning rate introduction). With probability at least
$1-c_g(\log n)^{-D}$,
$$
 \min_{0\le m\le\lfloor(\log n)^{M_T}\rfloor}
       \mathcal{L}(\vartheta_m)\le(\log n)^{-\zeta}.
$$
Writing $E=\mathcal{L}(\vartheta_1)$, the same event gives $E\le c_E$ for an
absolute constant $c_E$. If $E>\varepsilon$, then, up to the first index
$\tau_\varepsilon\ge1$ with $\mathcal{L}(\vartheta_{\tau_\varepsilon})\le\varepsilon$,
$$
 \mathcal{L}(\vartheta_m)\le
 E\exp\{-\tfrac12\eta_\infty n\mu(m-1)\},
 \qquad 1\le m\le\tau_\varepsilon,
$$
and
$$
 \tau_\varepsilon\le1+
 \left\lceil\frac4{\eta_\infty n\mu}
                    \log\frac{2E}{\varepsilon}\right\rceil.
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Complete main theorem | `finiteWidthFirstHitting`<br>`sourceFiniteWidthLossMinimum_le_of_mem` | [FiniteWidthFirstHitting.lean](MMNNTrain/Paper/FiniteWidthFirstHitting.lean) |

Secondary manuscript reference: `thm: main`.

### 2. Capture from trajectory conditions

Mathematical statement:

Let $E := \mathcal{L}(\vartheta_1) > \varepsilon$. Suppose the following conditions hold for $1\le m\le N$,
$$
        \begin{aligned}
        & \text{ regularity} \qquad &&
        \sup_{0\le s\le1}
        \|\nabla^2_{\vartheta}\mathcal{L}((1-s)\vartheta_m+s\vartheta_{m+1})\|
        \le H_{\mathcal{L}}, \\
        & \text{ stability} \qquad &&  2\eta_{\infty} H_{\mathcal{L}} \le 1,\\ &\text{ Polyak–Łojasiewicz}\qquad &&
        \|\nabla_{\vartheta}\mathcal{L}(\vartheta_m)\|^2 \ge n \mu \mathcal{L}(\vartheta_m),
        \end{aligned}
$$
    where $N = \lceil \frac{4}{\eta_{\infty} n \mu }
    \log(\frac{2E}{\varepsilon})\rceil$. Then,
$$
        \inf_{1\le m\le N+1} \mathcal{L}(\vartheta_m) \le \varepsilon.
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Stopped-prefix descent and least-hit scaffold | `ScheduledMMNNRun.firstHit_geometric_of_halfDescent_captureOrPL` | [StoppedTrajectoryPrefix.lean](MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryPrefix.lean) |
| Trajectory-to-capture scaffold | `TrajectoryConditions.captureBy_paperHorizon` | [Trajectory.lean](MMNNTrain/Dynamics/StoppedPath/Trajectory.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: decay`.

### 3. Effective dimension of the shell covariance

Mathematical statement:

For $\Theta\in\mathfrak C_{\rm sh}$ define
$$
\begin{aligned}
 \phi_{k,\Theta}(x)&:=\sin(W_k\cdot\Theta(x)+B_k),\\
 (X_\Theta z)(x)&:=\frac1{\sqrt n}
       \sum_{k=1}^nz_k\phi_{k,\Theta}(x),
 \qquad \mathscr B_\Theta:=X_\Theta X_\Theta^*.
\end{aligned}
$$
With $\mu=q/\Lambda$, put
$$
 K_{\rm eff}:=2K_{\rm sh}.
$$
and then, on the row-covariance event
$$
 \frac1n\sum_{k=1}^nW_kW_k^\top
 \preceq\frac{2}{3r}I_r,
$$
$$
 {\rm tr}\{\mathscr B_\Theta(\mathscr B_\Theta+\mu I/2)^{-1}\}
 \le5\Lambda q^{-1/3}(\log n)^{K_{\rm eff}}
$$
uniformly throughout $\mathfrak C_{\rm sh}$.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Shell effective-dimension estimates | `initializationPostFirstKick_readableEffectiveDimension_half_le_five_scale` | [InitializationPostKickReadableEffectiveDimension.lean](MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickReadableEffectiveDimension.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: readable effective dimension`.

### 4. Population target parametrix

Mathematical statement:

Let $V_{\rm tgt}:={\rm span}\{1,g\}$.  Put
$$
 K_{\rm prof}:=2K_{\rm sh},
 \qquad K_{\rm tgt}:=10K_{\rm sh}.
$$
If $\lambda>K_{\rm tgt}$ and $n$ is sufficiently large,
then, uniformly for $\Theta\in\mathfrak C_{\rm sh}$ and
$v\in V_{\rm tgt}$, there is
$h_{\Theta,v}\in\mathcal{H}$ such that
$$
\begin{aligned}
 \|h_{\Theta,v}\|
 &\le c_g\Lambda(\log n)^{K_{\rm prof}}\|v\|,
 \\
 \|v-\overline{\mathscr B}_\Theta h_{\Theta,v}\|^2
 &\le c_g\left\{
 \Lambda^{-2}(\log n)^{20K_{\rm sh}}
 +\Lambda^{-1}(\log n)^{K_{\rm tgt}}
       \sqrt{\log\log n}\right\}\|v\|^2.

\end{aligned}
$$
The construction is deterministic once $\Theta$ is fixed; only the
fixed constant $c_g$ depends on the Fourier coefficients or degree of
$g$.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Parametrix-to-resolvent proof support | `resolvent_quadratic_le_of_parametrix_norm` | [TargetParametrixResolventTransfer.lean](MMNNTrain/Model/Target/TargetParametrixResolventTransfer.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: readable target parametrix`.

### 5. Empirical target ridge

Mathematical statement:

Assume $\lambda>K_{\rm tgt}$.
Then, with failure probability at most $n^{-D-6}$, uniformly for
$\Theta\in\mathfrak C_{\rm sh}$ and $v\in V_{\rm tgt}$,
$$
 \mu\langle v,(\mathscr B_\Theta+\mu I)^{-1}v\rangle
 \le c_g\left\{
 q(\log n)^{K_{\rm prof}}
 +\Lambda^{-1}(\log n)^{K_{\rm tgt}}
       \sqrt{\log\log n}\right\}\|v\|^2.
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Empirical/population ridge proof support | `quadratic_lower_on_targetL2Subspace_of_populationParametrix_opNorm` | [TargetParametrixEmpiricalPopulationRidgeTransfer.lean](MMNNTrain/Model/Target/TargetParametrixEmpiricalPopulationRidgeTransfer.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: readable target ridge`.

### 6. Entry spectral filters commute with the entry kernel and satisfy low/high spectral energy bounds.

Mathematical statement:

The operators $\mathcal{P}_{\rm low}$ and $\mathcal{P}_{\rm high}$ satisfy the following properties:


- $[ \mathcal{P}_{\rm low}, \mathscr{K}_1 ]  = [ \mathcal{P}_{\rm high}, \mathscr{K}_1 ] =  0$, where $[\cdot, \cdot]$ denotes the commutator.

- $\mathcal{P}_{\rm high} \mathscr{K}_1 \mathcal{P}_{\rm high} \succeq \frac{3\mu}{2} \mathcal{P}_{\rm high}.$

- $\|\mathcal{P}_{\rm low} \mathcal{J}_1\|_{\rm op}^2 \le 2 n \mu$.

- $\|({\rm Id} - \mathcal{P}_{\rm high} ) \mathcal{J}_1\|_{\rm op}^2 \le \frac{3}{2} n \mu$.

- $\|({\rm Id} - \mathcal{P}_{\rm high}) h\|\le 2 \|\mathcal{P}_{\rm low} h\|$ for any $h\in L^2(\mathcal{I})$.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Model-coupled operator/filter helper | `positiveRidgeLowFilter_relative_complement_coercive` | [PositiveRidgeLowFilter.lean](MMNNTrain/Model/Operators/PositiveRidgeLowFilter.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: filters`.

### 7. Small kernel movement preserves high-filter coercivity and bounds the low-filter commutator.

Mathematical statement:

If $\|\mathscr{K}_m - \mathscr{K}_1\|_{\rm op} \le \delta \le \frac{\mu}{8}$, then


- $\mathcal{P}_{\rm high} \mathscr{K}_m \mathcal{P}_{\rm high} \succeq \frac{11 \mu}{8} \mathcal{P}_{\rm high}$.

- $\|({\rm Id} - \mathcal{P}_{\rm high})\mathcal{J}_m\|^2 \le \frac{13}{8} n \mu$.

- $\| [\mathcal{P}_{\rm low}, \mathscr{K}_m]\|_{\rm op} \le 2\delta$.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Nearby-operator coercivity with the rational ridge filter; not the three sharp spectral-filter conclusions above | `positiveRidgeLowFilter_moving_coercive` | [PositiveRidgeMovingCoercivity.lean](MMNNTrain/Model/Operators/PositiveRidgeMovingCoercivity.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: filter-perturb`.

### 8. Small low-filter residual and kernel movement imply PL whenever the loss exceeds epsilon.

Mathematical statement:

Suppose $\|\mathscr{K}_m - \mathscr{K}_1\|\le \frac{\mu}{8}$ and $\|\mathcal{P}_{\rm low} e_m\|\le \frac{\sqrt{\varepsilon}}{8}$.
    If $\mathcal{L}(\vartheta_m) > \varepsilon$, then the  (PL) condition holds,
$$
        \|\nabla_{\vartheta}\mathcal{L}(\vartheta_m)\|^2 \ge n\mu \mathcal{L}(\vartheta_m).
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Small rational-filter residual and operator drift imply quadratic coercivity; the network gradient identity is a further step | `positiveRidgeLowFilter_moving_coercive` | [PositiveRidgeMovingCoercivity.lean](MMNNTrain/Model/Operators/PositiveRidgeMovingCoercivity.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: reduction i`.

### 9. The low-filter residual is bounded by its entry value plus accumulated commutator and Taylor forcing.

Mathematical statement:

Let $z_m = \mathcal{P}_{\rm low} e_m$. If $\eta_m \|\mathcal{J}_m\|^2 \le 1$ for all $1\le m\le N$, then
$$
        \|z_{j+1}\|\le \|z_1\| + \sum_{m = 1}^{j} \|F_{m}\|,
        \qquad 1\le j\le N,
$$
    where
$$
        F_m = -\eta_m [\mathcal{P}_{\rm low}, \mathcal{J}_m \mathcal{J}_m^{\ast}] e_m + \mathcal{P}_{\rm low} \mathcal{R}_{m}.
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Fixed-filter residual-recursion scaffold | `finiteRangeSmoothSpectralMultiplier_residual_bound_of_drift_prefix` | [FixedEntryFilterResidualRecursion.lean](MMNNTrain/Dynamics/Descent/FixedEntryFilterResidualRecursion.lean) |
| Actual-run moving-drift proof support | `sum_movingOperatorForcing_le` | [ActualFixedFilterMovingDriftBudget.lean](MMNNTrain/Dynamics/Descent/ActualFixedFilterMovingDriftBudget.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: Plow e_m`.

### 10. Kernel, curvature, stability, and accumulated-forcing bounds propagate PL before capture.

Mathematical statement:

Suppose that for all $1\le m\le N$,
$$
    \begin{aligned}
        &\text{ kernel perturbation}\qquad && \|\mathscr{K}_m - \mathscr{K}_1\|\le \delta \le \frac{\mu}{8},\\
        & \text{ regularity} \qquad &&
        \sup_{0\le s\le1}
        \|\nabla^2_{\vartheta}\mathcal{L}((1-s)\vartheta_m+s\vartheta_{m+1})\|
        \le H_{\mathcal{L}}, \\
        & \text{ stability} \qquad &&  2\eta_{\infty} H_{\mathcal{L}} \le 1,\qquad 2\eta_\infty \|\mathcal{J}_m\|^2 \le 1,\\
        & \text{ curvature} \qquad && \sup_{0\le s\le 1}\|\nabla^2_{\vartheta}  f_{s \vartheta_m + (1-s)\vartheta_{m+1}}\|_{\rm op} \le H_{f}, \\
        & \text{ residual estimate}\qquad &&     \|\mathcal{P}_{\rm low} e_1\| + 4 n\delta N \eta_{\infty} \sqrt{2E} +  2 H_f \eta_{\infty} E \le \frac{\sqrt{\varepsilon}}{8}.
    \end{aligned}
$$
Then the conditions in Theorem~(lem: decay) hold at every index before capture, where
$N=\lceil \frac{4}{\eta_{\infty}n\mu}
\log(\frac{2E}{\varepsilon})\rceil$.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Stopped-prefix descent and least-hit scaffold | `ScheduledMMNNRun.firstHit_geometric_of_halfDescent_captureOrPL` | [StoppedTrajectoryPrefix.lean](MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryPrefix.lean) |
| Actual-run moving-drift proof support | `sum_movingOperatorForcing_le` | [ActualFixedFilterMovingDriftBudget.lean](MMNNTrain/Dynamics/Descent/ActualFixedFilterMovingDriftBudget.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: decay ii`.

### 11. Capture from uniform spatial conditions

Mathematical statement:

Assume $E>\varepsilon$ and $n\eta_\infty\mu\le1/4$. Put
$$
 \rho_*=4\sqrt{\frac{2E}{n\mu}\log(2E/\varepsilon)},
 \qquad
 \mathfrak U_*:=\{\vartheta:\|\vartheta-\vartheta_1\|\le\rho_*,
                    \ \mathcal{L}(\vartheta)\le2E\}.
$$
Suppose that throughout $\mathfrak U_*$,
$$
    \begin{aligned}
        &\text{ kernel perturbation}\qquad && \|\mathscr{K}_{\vartheta} - \mathscr{K}_1\|\le \delta \le \frac{\mu}{8},\\
        & \text{ regularity} \qquad && \|\nabla^2_{\vartheta}  \mathcal{L}(\vartheta)\| \le H_{\mathcal{L}}, \\ & \text{ stability} \qquad &&  2\eta_{\infty} H_{\mathcal{L}} \le 1,\qquad 2\eta_\infty \|\mathcal{J}_{\vartheta}\|^2 \le 1,\\
        & \text{ curvature} \qquad && \|\nabla^2_{\vartheta}  f_{\vartheta}\| \le H_{f}, \\
        & \text{ residual estimate}\qquad &&
        \|\mathcal{P}_{\rm low} e_1\|
        +\frac{32\delta}{\mu}
          \log\left(\frac{2E}{\varepsilon}\right)\sqrt{2E}
        +2H_f\eta_{\infty}E\le\frac{\sqrt{\varepsilon}}8.
    \end{aligned}
$$
Assume also the one-candidate-step margin
$$
 4\eta_\infty\sqrt E\,
 \sup_{\vartheta\in\mathfrak U_*}\|\mathcal{J}_\vartheta\|_{\rm op}
 \le\frac{\rho_*}{10}.
$$
Then the exact simultaneous gradient-descent trajectory satisfies
$$
 \min_{1\le m\le N+1}\mathcal{L}(\vartheta_m)\le\varepsilon,
 \qquad
 N=\left\lceil \frac{4}{\eta_{\infty}n\mu}
 \log\left(\frac{2E}{\varepsilon}\right)\right\rceil.
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Initialized spatial-capture adapter | `initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent` | [InitializationPostKickScheduledSpatialCapture.lean](MMNNTrain/Initialization/EntryKick/Schedules/InitializationPostKickScheduledSpatialCapture.lean) |
| Deterministic spatial-capture proof | `ScheduledMMNNRun.firstHit_geometric_of_readableShell` | [ScheduledFixedFilterSpatialCapture.lean](MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: decay iii`.

### 12. Uniform synthesis bounds

Mathematical statement:

For every fixed $D>0$, with probability at least $1-n^{-D}$,
simultaneously for every $\Theta\in\mathfrak C_{\rm an}(4)$,
$$
 \|\mathfrak S_\Theta\|_{\rm op}\le2\sqrt n,
 \qquad
 \|\mathfrak T_\Theta\|_{\rm op}\le2\sqrt{n/r},
 \qquad
 \sup_x\|\mathfrak T_\Theta(x)\|_{\ell^2_n\to\ell^2_r}
        \le2\sqrt{n/r}.
$$
In fact, on the row-covariance event used in the proof, the conclusion
holds for every measurable hidden curve, with no coefficient bound.
No shell parameter $\Lambda$ occurs.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Uniform synthesis paper estimates | `eventually_initializationUniformSynthesisBounds` | [InitializationUniformSynthesisBounds.lean](MMNNTrain/Initialization/Fields/Uniform/InitializationUniformSynthesisBounds.lean) |

Secondary manuscript reference: `lem: S op`.

### 13. Uniform initialized Gaussian fields

Mathematical statement:

For every fixed $D>0$, there is $c_D>0$ such that, with probability
at least $1-n^{-D}$,
$$
\begin{aligned}
 \sup_{\Theta\in\mathfrak C_{\rm an}(4)}\sup_{x\in\mathcal{I}}
      \|\mathfrak T_\Theta A_0(x)\|
 &\le c_D\frac{\log n}{\sqrt{\log\log n}},
 \\
 \sup_{\Theta\in\mathfrak C_{\rm an}(4)}\sup_{x\in\mathcal{I}}
      \|M_{A_0,\Theta}(x)\|_{\rm op}
 &\le\frac{c_D\log n}{\sqrt{r\log\log n}}.

\end{aligned}
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Supporting initialized field bounds; not asserted to be the complete initial-A0 field lemma. | `eventually_initializationPostKickTA1_event_and_uniform_pointwise_fields` | [EntryAmplitude.lean](MMNNTrain/Paper/EntryAmplitude.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: net`.

### 14. Initialized residual cap

Mathematical statement:

For every fixed $D>0$, with probability at least
$1-c_D(\log n)^{-D}$,
$$
 |C_0|\le1,\qquad \|A_0\|\le2,
 \qquad \|e_0\|\le c_D\sqrt{\log\log n}.
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Paper-lemma owner | `eventually_initializationPaperInitialResidualLemma` | [InitializedResidual.lean](MMNNTrain/Paper/InitializedResidual.lean) |

Secondary manuscript reference: `lem: initial residual`.

### 15. Uniform first-kick and renewal event

Mathematical statement:

For every $D>0$, define
$$
 K_{\rm kick}:=\frac D3+\frac{\delta_{\rm exp}}2,
 \qquad
 K_{\rm sh}:=\frac D3+\delta_{\rm exp}.
$$
Choose
$\lambda$ and $R$ so that, for all sufficiently large $n$,
$$
\begin{aligned}
 \Lambda(\log n)^{-K_{\rm sh}}
 &\ge8(\log n)^{K_{\rm sh}},\\
 \Lambda^2(\log n)^{-4K_{\rm sh}}
 &\ge5000\log n,\\
 r&\ge(\log n)^2.

\end{aligned}
$$
Then,
outside probability $c_g(\log n)^{-D}$,
$$
\begin{aligned}
 (\log n)^{-K_{\rm sh}}
 &\le\inf_{v\in\mathcal Q_n}\|Z_v\|
 \le\sup_{v\in\mathcal Q_n}\|Z_v\|
 \le(\log n)^{K_{\rm sh}},
 \\
 \sup_{v\in\mathcal Q_n}\max_{i\le r}|Z_{v,i}|
 &\le\frac{(\log n)^{K_{\rm sh}}}{\sqrt r}.

\end{aligned}
$$
Moreover, for every $x,y\in[-1,1]$,
$$
\begin{aligned}
 \frac{\|\Theta_1(x)\|}{\sqrt r},\quad
 \frac{\|\Delta_{xy}\Theta_1\|}{\sqrt r}
 &\in
 [\Lambda(\log n)^{-2K_{\rm sh}},
  \Lambda(\log n)^{2K_{\rm sh}}],
 \\
 \inf_{x,y}\frac{\|\Theta_1(x)-\Theta_0(y)\|}{\sqrt r}
 &\ge\frac12\Lambda(\log n)^{-2K_{\rm sh}}.

\end{aligned}
$$
The same event gives
$$
 \max_{2\le j\le8}\sup_{x\in\mathcal{I}}
 \frac{\|\Theta_1^{(j)}(x)\|}{\sqrt r\,\Lambda}
 \le(\log n)^{2K_{\rm sh}}.
$$
It also includes the row-covariance event
(eq: effective row hypothesis); Lemma~(lem: gauss) shows
that adding this event changes the failure probability by at most
$2e^{-c_{\rm abs}n}$.
Conditional on the inner initialization $(w,b,a_0,c_0)$, define the
following deterministic shell tube (the divided difference is
(eq: divided difference definition)):
$$
\begin{aligned}
 \mathfrak C_{\rm sh}:=\bigg\{\Theta\in\mathfrak C_{\rm an}(4):\quad
 &\min\left\{\frac{\|\Theta(x)\|}{\sqrt r},
       \frac{\|\Delta_{xy}\Theta\|}{\sqrt r}\right\}
 \ge\frac13\Lambda(\log n)^{-2K_{\rm sh}},\\
 &\max\left\{\frac{\|\Theta(x)\|}{\sqrt r},
       \frac{\|\Delta_{xy}\Theta\|}{\sqrt r}\right\}
 \le3\Lambda(\log n)^{2K_{\rm sh}},\\
 &\inf_{x,y}\frac{\|\Theta(x)-\Theta_0(y)\|}{\sqrt r}
 \ge\frac16\Lambda(\log n)^{-2K_{\rm sh}},\\
 &\max_{2\le j\le8}\sup_x
 \frac{\|\Theta^{(j)}(x)\|}{\sqrt r\Lambda}
 \le3(\log n)^{2K_{\rm sh}}
 \quad\text{for all }x,y\in\mathcal{I}\bigg\}.
\end{aligned}
$$
The two inequalities on the first line are componentwise: each of the
two displayed normalized norms lies in the stated interval.  This
class is fixed before $(W,B,A_0)$ are exposed.  The factor-three slack
and (eq: readable entry geometry)--
(eq: readable shell derivatives) show that it contains
$\Theta_1$ on the event above.
With $\delta_{\rm ren}:=n^{-2/5}$,
the three old--new covariance blocks satisfy, uniformly throughout
this deterministic tube,
$$
\begin{aligned}
 &\sup_{\Theta\in\mathfrak C_{\rm sh}}\left\{
 \left\|\frac1n\mathfrak S_{\Theta}
                  \mathfrak S_{\Theta_0}^*\right\|_{\rm op}
 +\left\|\frac1n\mathfrak T_{\Theta}
                  \mathfrak S_{\Theta_0}^*\right\|_{\rm op}
 +\left\|\frac1n\mathfrak S_{\Theta}
                  \mathfrak T_{\Theta_0}^*\right\|_{\rm op}\right\}
 \le3\delta_{\rm ren}.

\end{aligned}
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Actual-initialization event and probability assembly | `eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate` | [InitializationPostKickExactKickPhysicalShell.lean](MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: readable shell renewal`.

### 16. Five-direction nondegeneracy of the surrogate score

Mathematical statement:

There is an absolute constant $\sigma_\star>0$ and, for every fixed
$D>0$, a base event with failure probability at most $3n^{-D-8}$ on
which the surrogate construction below satisfies
$$
 \inf_v s_5(\mathsf K_{c,n}^{1/2}M_v
                  \mathsf K_{s,n}^{1/2})\ge\sigma_\star/2

$$
uniformly over the point and compactified chord charts.  Conditional
on the base variables, the Gaussian field
$Y_v=\mathsf K_{c,n}^{1/2}M_v\widetilde e_0$ satisfies
$$
 \mathbb{P}_\xi\{\inf_v\|Y_v\|\le u\}
 \le c_{g,D}(\log\log n)u^3
     +(\log n)^{-D-2},
 \qquad0<u\le1.

$$
The constant $\sigma_\star$ depends only on the fixed initialization
law, not on $g,n,r$, or the hyperparameters.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Supporting estimates, not a claim of standalone full-lemma closure | `exists_measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_kernelAdapted_det_pos` | [SurrogateFiveNondegeneracy.lean](MMNNTrain/Paper/SurrogateFiveNondegeneracy.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: surrogate five nondegeneracy`.

### 17. Uniform lower bound for the exact kick

Mathematical statement:

Let $K=K_{\rm kick}$ as in (eq: explicit Ksh) and assume
$r\ge(\log n)^2$.  On the base event of
Lemma~(lem: surrogate five nondegeneracy), outside an additional
conditional probability at most
$c_g(\log n)^{-D}+2e^{-r/100}$,
$$
 \inf_{v\in\mathcal Q_n}\|Z_v\|
 \ge\frac1{40}(\log n)^{-K}.

$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Supporting estimates, not a claim of standalone full-lemma closure | `measureReal_exactScoreProjected_abs_gt_le_of_rowCovariance_rowFourth` | [ExactKick.lean](MMNNTrain/Paper/ExactKick.lean) |
| Paper-specific grid or probability-ledger proof step | `exactKickPointH10Scheduled_pointScore_norm_le_of_not_mem_failureEvent` | [ExactKickPointScoreH10GridPromotion.lean](MMNNTrain/Paper/ExactKickPointScoreH10GridPromotion.lean) |
| Paper-specific grid or probability-ledger proof step | `eventually_measureReal_actualFirstUpdateCorrection_bad_le_logTail_of_largeKickExponent` | [ExactKickPointScoreScheduledClosure.lean](MMNNTrain/Paper/ExactKickPointScoreScheduledClosure.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: exact kick lower`.

### 18. Uniform kick upper bounds and derivatives

Mathematical statement:

On the initialized curve envelope
(eq: initialized curve envelope), the initialized residual,
and the row-covariance and row-fourth-moment events, outside
amplitude probability at most
$c_g(\log n)^{-D}$,
$$
\begin{aligned}
 \sup_{v\in\mathcal Q_n}\|Z_v\|
 &\le(\log n)^{K_{\rm sh}},
 \\
 \sup_{v\in\mathcal Q_n}\max_{i\le r}|Z_{v,i}|
 &\le\frac{(\log n)^{K_{\rm sh}}}{\sqrt r}.

\end{aligned}
$$
The same event controls the kick sections differentiated through order
eight and consequently implies
(eq: readable shell derivatives).

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Supporting estimates, not a claim of standalone full-lemma closure | `measureReal_exactScoreProjected_abs_gt_le_of_rowCovariance_rowFourth` | [ExactKick.lean](MMNNTrain/Paper/ExactKick.lean) |
| Paper-specific moment, environment, or chord proof step | `lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_rowCovariance_rowFourth` | [ExactKickUpperMoment.lean](MMNNTrain/Paper/ExactKickUpperMoment.lean) |
| Paper-specific moment, environment, or chord proof step | `lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_scheduled_rowCovariance_rowFourth` | [ExactKickUpperMomentSchedule.lean](MMNNTrain/Paper/ExactKickUpperMomentSchedule.lean) |
| Paper-specific moment, environment, or chord proof step | `measure_exactKickCoordinate_abs_gt_scaled_logpow_le_of_moment` | [ExactKickUpperMomentLogTail.lean](MMNNTrain/Paper/ExactKickUpperMomentLogTail.lean) |
| Paper-specific moment, environment, or chord proof step | `eventually_measureReal_exactKickUpperAmplitudeMomentGoodSampleEvent_compl_le` | [ExactKickUpperEnvironment.lean](MMNNTrain/Paper/ExactKickUpperEnvironment.lean) |
| Paper-specific moment, environment, or chord proof step | `measurableSet_exactKickUpperAmplitudeMomentGoodSampleEvent` | [ExactKickUpperEnvironmentConditional.lean](MMNNTrain/Paper/ExactKickUpperEnvironmentConditional.lean) |
| Paper-specific moment, environment, or chord proof step | `lintegral_exactKickPointScoreIteratedDerivativeH10Coordinate_rpow_on_goodEnvironment_le` | [ExactKickPointH10EnvironmentMoment.lean](MMNNTrain/Paper/ExactKickPointH10EnvironmentMoment.lean) |
| Paper-specific moment, environment, or chord proof step | `measure_iUnion_exactKickChord_abs_gt_scaled_logpow_le_of_H10Moments` | [ExactKickPointH10FiniteUnion.lean](MMNNTrain/Paper/ExactKickPointH10FiniteUnion.lean) |
| Paper-specific moment, environment, or chord proof step | `lintegral_initialHiddenKickPointScoreH10RowEnergy_rpow_le` | [ExactKickPointH10Moment.lean](MMNNTrain/Paper/ExactKickPointH10Moment.lean) |
| Paper-specific moment, environment, or chord proof step | `eventually_measureReal_frozenReferenceCovarianceNorm_bad_le` | [ExactKickPointH10ChordSchedule.lean](MMNNTrain/Paper/ExactKickPointH10ChordSchedule.lean) |
| Paper-specific moment, environment, or chord proof step | `measure_iUnion_exactKickPointH10CoordinateDerivative_goodEnvironment_abs_gt_scaled_logpow_le` | [ExactKickPointH10GoodEnvironmentTail.lean](MMNNTrain/Paper/ExactKickPointH10GoodEnvironmentTail.lean) |
| Paper-specific moment, environment, or chord proof step | `measurable_initialHiddenKickPointScoreH10RowEnergy_on_unitFrequency` | [ExactKickPointH10Measurability.lean](MMNNTrain/Paper/ExactKickPointH10Measurability.lean) |
| Paper-specific moment, environment, or chord proof step | `eventually_measureReal_exactKickPointH10ScheduledTail_le` | [ExactKickPointH10ScheduledTail.lean](MMNNTrain/Paper/ExactKickPointH10ScheduledTail.lean) |
| Paper-specific moment, environment, or chord proof step | `norm_initialHiddenKickCompactifiedChordScoreEuclideanVector_le_three_mul_pointH10RowEnergy` | [ExactKickPointH10ChordTail.lean](MMNNTrain/Paper/ExactKickPointH10ChordTail.lean) |
| Paper-specific moment, environment, or chord proof step | `lintegral_initialHiddenKickPointScoreH10Coordinate_rpow_le` | [ExactKickPointH10CoordinateMoment.lean](MMNNTrain/Paper/ExactKickPointH10CoordinateMoment.lean) |
| Reusable analysis/inequalities scaffold | `sqrt_sum_sq_rpow_le_card_mul_sum_rpow` | [FiniteHilbertRpow.lean](MMNNTrain/Scaffold/Analysis/Inequalities/FiniteHilbertRpow.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: exact kick upper`.

### 19. Uniform old--new renewal on the deterministic tube

Mathematical statement:

Assume (eq: renewal margin readable) and the row-covariance and
row-moment events.  Conditional on the inner variables, outside
probability at most $n^{-D-8}$ in the outer rows and phases, every
$\Theta\in\mathfrak C_{\rm sh}$ satisfies
(eq: readable renewal).

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Paper-specific renewal proof step | `integral_outerFeatureRowPair_weighted_sin_cos_affine_covariance_abs_le_renewal_envelope` | [DeterministicTubeRenewal.lean](MMNNTrain/Paper/DeterministicTubeRenewal.lean) |
| Paper-specific renewal proof step | `measureReal_iUnion_norm_ge_le_deterministicTubeRenewalRowPairMeanCentered_pi` | [DeterministicTubeRenewalHilbertRow.lean](MMNNTrain/Paper/DeterministicTubeRenewalHilbertRow.lean) |
| Paper-specific renewal proof step | `norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_score_and_initialCurveEnvelope` | [DeterministicTubeRenewalHilbertGrid.lean](MMNNTrain/Paper/DeterministicTubeRenewalHilbertGrid.lean) |
| Paper-specific renewal proof step | `eventually_selectedTubeRenewalTubePopulationMargins` | [DeterministicTubeRenewalHilbertAnalyticClass.lean](MMNNTrain/Paper/DeterministicTubeRenewalHilbertAnalyticClass.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: deterministic tube renewal`.

### 20. The entry amplitude is a regular anchor

Mathematical statement:

For every fixed $D>0$, there is $c_D>0$ such that, with probability at
least $1-c_D(\log n)^{-D}$,
$$
\begin{aligned}
 \|A_1-A_0\|
 &\le \frac{2c_D\sqrt r\,\Lambda\sqrt{\log\log n}}{\sqrt n},
 \\
 \sup_{\Theta\in\mathfrak C_{\rm an}(4)}
 \|\mathfrak T_\Theta A_1\|_{L^2(\mathcal{I};\mathbb{R}^r)}
 &\le L_1,
 \\
 \sup_{\Theta\in\mathfrak C_{\rm an}(4)}\sup_{x\in\mathcal{I}}
 \|M_{A_1,\Theta}(x)\|_{\rm op}
 &\le \frac{L_1}{\sqrt r},

\end{aligned}
$$
where one may take
$$
 L_1=c_D\left\{\frac{\log n}{\sqrt{\log\log n}}
                 +\Lambda\sqrt{\log\log n}\right\}.
$$
In particular, $L_1$ is a fixed polylogarithm and contains no positive
power of $r$.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Paper-lemma owner | `eventually_initializationPostKickTA1_paperLemma` | [EntryAmplitude.lean](MMNNTrain/Paper/EntryAmplitude.lean) |

Secondary manuscript reference: `lem: T A_1`.

### 21. Finite-rank conditional split

Mathematical statement:

Use the auxiliary Sobolev space
$\mathcal A=H^{10}(\mathcal{I})$, and, conditional on the non-amplitude
environment, define
$$
\begin{aligned}
 X_0z&:=n^{-1/2}\mathfrak S_{\Theta_0}z\in\mathcal A,\\
 Y_0z&:=n^{-1/2}\mathfrak T_{\Theta_0}z\in\mathcal A^r,
 \qquad \mathbf L_0:=(X_0,Y_0).
\end{aligned}
$$
Put $d=C_0-g$ and
$$
 (\mathcal R_nF)(x)
 :=\int_{\mathcal{I}}\left\{1+\sum_{j=1}^ns_j(x)s_j(y)\right\}
 F(y)\,\mathrm d\mu_{\mathcal{I}}(y).
$$
For any amplitude coordinate $z\in\mathbb{R}^n$, the exact first hidden
update is
$$
 \Theta_1(z)=\mathfrak F(\mathbf L_0z)
 :=\Theta_0-\eta_0\mathcal R_n[(d+X_0z)(Y_0z)].
$$
Outside non-amplitude probability at most $n^{-D-6}$, there are an
integer $M=\lceil c_D\log n\rceil$, a componentwise Legendre
projector $\Pi_M$, and an operator
$$
 \mathbf S_0:=\Pi_M\mathbf L_0,\qquad
 \operatorname{rank}\mathbf S_0\le p:=(r+1)(M+1),
$$
such that
$$
 \|\mathbf L_0-\mathbf S_0\|_{{\rm HS}
 (\mathbb{R}^n,\mathcal A\oplus\mathcal A^r)}\le n^{-20}.
$$
The singular-value decomposition is taken in the
$L^2\oplus(L^2)^r$ Hilbert norm, with no rank normalization.  With
$\tau=n^{-1/8}$, let $P_h,P_s,P_0$ be its right singular projections
for singular values in $[\tau,\infty)$, $(0,\tau)$, and $\{0\}$,
respectively.  Then
$$
 P_h+P_s+P_0=I,\quad
 \operatorname{rank}(P_h+P_s)\le p,\quad
 \|\mathbf S_0P_s\|_{\rm op}\le\tau,\quad
 \mathbf S_0P_0=0.
$$
The vectors $\xi_h=P_h\xi$, $\xi_s=P_s\xi$, and $\xi_0=P_0\xi$ are
independent centered Gaussians with respective covariances
$P_h/3,P_s/3,P_0/3$.  Define
$$
\begin{aligned}
 \Theta^{\rm ref}&:=\mathfrak F(\mathbf L_0\xi_h),&
 \Theta^s&:=\mathfrak F(\mathbf L_0(\xi_h+\xi_s)),\\
 X_{\rm ref}&:=n^{-1/2}\mathfrak S_{\Theta^{\rm ref}},&
 X_s&:=n^{-1/2}\mathfrak S_{\Theta^s}.
\end{aligned}
$$
Outside conditional amplitude probability at most
$(\log n)^{-D-6}$, the following estimates hold simultaneously:
$$
\begin{aligned}
 r^{-1/2}\|\Theta_1-\Theta^{\rm ref}\|_{\mathcal A^r}
 &\le n^{-1/9},\\
 r^{-1/2}\|\Theta_1-\Theta^s\|_{\mathcal A^r}
 &\le n^{-19},\\
 \|X_{\Theta_1}-X_{\rm ref}\|_{\rm op}
 +\|X_{\Theta_1}-X_{\rm ref}\|_{\rm HS}
 &\le n^{-1/9},\\
 \|(X_{\Theta_1}-X_{\rm ref})\xi\|
 &\le n^{-1/9}.

\end{aligned}
$$
Here and below feature-operator norms have codomain $\mathcal{H}$.
On the intersection with the shell event, the reference curves belong
to $\mathfrak C_{\rm sh}$ and
$$
 \|X_{\rm ref}P_h\|_{\rm op}\le3\tau^{-1}\delta_{\rm ren},
 \qquad
 \|X_{\rm ref}\xi_h\|\le n^{-1/4}.
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Spectral-complement norm estimate only; not the complete H10 compression and Gaussian split statement. | `norm_sourceActualCompressionStrictHighComplement_apply_le` | [InitializationActualCompressionSpectralCutoff.lean](MMNNTrain/Initialization/Compression/Spectral/InitializationActualCompressionSpectralCutoff.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: entry split`.

### 22. Adaptive initialized field at entry

Mathematical statement:

Let $\mathscr B_1=\mathscr B_{\Theta_1}$ and
$\mathcal{P}_{\rm low}=\chi(\mathscr K_1/\mu)$.  Conditional on the
non-amplitude environment, restrict to the compression,
row-covariance, and uniform-renewal events of
Lemmas~(lem: entry split) and (lem: readable shell renewal).
There is an amplitude bad event $\mathcal B_{\rm ad}$ such that,
with $\mathcal E_{\rm shell}$ denoting the shell event,
$$
 \mathbb{P}_\xi(\mathcal E_{\rm shell}\cap\mathcal B_{\rm ad})
 \le(\log n)^{-D-2},
$$
and on $\mathcal E_{\rm shell}\setminus\mathcal B_{\rm ad}$,
$$
 \|\mathcal{P}_{\rm low}X_{\Theta_1}\xi\|^2
 \le45q^{2/3}(\log n)^{K_{\rm eff}}+40n^{-1/5}.
$$
The probability statement is joint with the shell event.  It does not
assert a conditional Gaussian law after conditioning on that event.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Joint-shell probability adapter with explicit renewal/block-error hypotheses, not a standalone full proposition. | `measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le_of_renewal_and_blockError` | [InitializationPostKickAdaptiveLowFilterFieldBridge.lean](MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickAdaptiveLowFilterFieldBridge.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `prop: readable adaptive field`.

### 23. Entry energy without a Markov loss

Mathematical statement:

Conditional on a non-amplitude environment satisfying the compression,
renewal, and empirical-covariance events of
Lemmas~(lem: entry split) and
(lem: readable target ridge), there is an amplitude bad event
$\mathcal B_E$ such that
$$
 \mathbb{P}_\xi(\mathcal E_{\rm shell}\cap\mathcal B_E)
 \le c_g(\log n)^{-D-1},
$$
and, on $\mathcal E_{\rm shell}\setminus\mathcal B_E$,
$$
 \|X_{\Theta_1}\xi\|\le\frac34.
$$
Here the parameters satisfy $\lambda>2K_{\rm sh}$.

No individually audited full-statement declaration is identified in this index.
This is an explicit correspondence-audit gap, not a claim that the main theorem
has an additional hypothesis or that a similarly named module proves this lemma.

Secondary manuscript reference: `lem: sharp entry energy`.

### 24. The Lambda-dependent entry package

Mathematical statement:

Put
$$
 c_E:=2.
$$
Choose $Q,\lambda,R$ so that
$$
\begin{aligned}
 Q&\ge\tfrac32(\zeta+K_{\rm eff})+\delta_{\rm exp},
 \\
 \lambda&\ge\max\left\{
 \zeta+K_{\rm tgt}+\delta_{\rm exp},\,
 2K_{\rm sh}+\tfrac12+\delta_{\rm exp}\right\},
 \\
 R&\ge2.

\end{aligned}
$$
Then, with probability at least $1-c_g(\log n)^{-D}$, the first
update has the following properties:


- The hidden curve $\Theta_1$ has the point and chord scales,
 derivative bounds, and separation from $\Theta_0$ stated in
 Lemma~(lem: readable shell renewal).

- Its loss is bounded by the absolute constant
$$
 E:=\mathcal{L}(\vartheta_1)\le c_E.
$$

- With $\mu=q/\Lambda$ and
 $\mathcal{P}_{\rm low}=\chi(\mathscr K_1/\mu)$,
$$
 \|\mathcal{P}_{\rm low}e_1\|\le\frac{\sqrt\varepsilon}{32}.
$$

The bound $c_E=2$ is independent of the confidence exponent $D$;
the required threshold width may depend on $D$ and on $g$.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Paper-specific grid or probability-ledger proof step | `exactKickPointH10Scheduled_pointScore_norm_le_of_not_mem_failureEvent` | [ExactKickPointScoreH10GridPromotion.lean](MMNNTrain/Paper/ExactKickPointScoreH10GridPromotion.lean) |
| Paper-specific grid or probability-ledger proof step | `eventually_measureReal_actualFirstUpdateCorrection_bad_le_logTail_of_largeKickExponent` | [ExactKickPointScoreScheduledClosure.lean](MMNNTrain/Paper/ExactKickPointScoreScheduledClosure.lean) |
| Actual-initialization event and probability assembly | `eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate` | [InitializationPostKickExactKickPhysicalShell.lean](MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `prop: entry package`.

### 25. Response transport without a cross operator

Mathematical statement:

If $\|\vartheta-\vartheta_1\|\le\rho$ and the segment joining the two
states lies in the analytic class, then
$$
\begin{aligned}
 \sup_x\|\Theta_\vartheta(x)-\Theta_1(x)\|
 &\le\sqrt r\,d_\rho,
 \\
 \|P_\vartheta-P_1\|_{L^2(\mathcal{I};\mathbb{R}^r)}
 &\le u_\rho.

\end{aligned}
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| MMNN-specific ball transport estimates | `initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent` | [InitializationPostKickMatrixFieldBallHiddenTransport.lean](MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickMatrixFieldBallHiddenTransport.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: response transport`.

### 26. Spatial tangent-kernel perturbation

Mathematical statement:

On the uniform events above, suppose that the radius-$\rho$
parameter ball around $\vartheta_1$ is contained in the analytic
ambient class.  Then every state in that ball satisfies
$$
 \|\mathscr K_\vartheta-\mathscr K_1\|_{\rm op}
 \le\delta_\rho,
 \qquad
 \delta_\rho:=8d_\rho+4u_\rho(2L_1+u_\rho).
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| MMNN-specific ball transport estimates | `initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent` | [InitializationPostKickMatrixFieldBallHiddenTransport.lean](MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickMatrixFieldBallHiddenTransport.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `prop: kernel perturbation`.

### 27. Uniform regularity on the same ball

Mathematical statement:

Assume $d_\rho\le1$ and the radius-$\rho$ ball lies in the analytic
ambient class.  Uniformly over the stopped region
$$
 \{\vartheta:\|\vartheta-\vartheta_1\|\le\rho,
                  \ \mathcal{L}(\vartheta)\le2E\},
$$
$$
\begin{aligned}
 \|\mathcal{J}_\vartheta\|_{\rm op}
 &\le\mathcal J(\rho),
 \\
 \|\nabla_\vartheta^2f_\vartheta\|_{\rm op}
 &\le\mathcal H_f(\rho),
 \\
 \|\nabla_\vartheta^2\mathcal{L}(\vartheta)\|_{\rm op}
 &\le\mathcal H_{\mathcal{L}}(\rho,E).

\end{aligned}
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Paper-proposition estimates | `eventually_initializedPostEntryRegularityBounds_on_trainableBall_of_selectedLedgerEvent` | [RegularityBall.lean](MMNNTrain/Paper/RegularityBall.lean) |
| Selected regularity-envelope adapter | `eventually_selectedTA1_regularities_of_field_caps` | [InitializationSelectedTA1RegularityEnvelopeBounds.lean](MMNNTrain/Initialization/Trajectory/InitializationSelectedTA1RegularityEnvelopeBounds.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `prop: regularity ball`.

### 28. Capture from radius-dependent conditions

Mathematical statement:

Let $E=\mathcal{L}(\vartheta_1)>\varepsilon$ and assume the two entry conditions
$$
 E\le c_E,
 \qquad
 \|\mathcal{P}_{\rm low}e_1\|\le\frac{\sqrt\varepsilon}{32}.
$$
Assume also the uniform events in Lemmas~(lem: S op),
(lem: net), (lem: row fourth), and (lem: T A_1).  Put
$$
\begin{aligned}
 \rho_*&=4\sqrt{\frac{2E}{n\mu}
                     \log\left(\frac {2E}\varepsilon\right)},&
 d_*&=2\sqrt{\frac nr}\rho_*,
 \\
 \delta_*&=8d_*+4(L_1+1)d_*
       \{2L_1+(L_1+1)d_*\}.

\end{aligned}
$$
Assume that every state in the radius-$\rho_*$ ball around
$\vartheta_1$ has its hidden coefficients in
$\mathfrak C_{\rm an}(4)$.  Suppose also that $n\eta_\infty\mu\le1/4$ and
$$
 d_*\le1,
 \qquad
 \delta_*\le
 \min\left\{\frac\mu8,
  \frac{\mu\sqrt\varepsilon}
  {1024\sqrt{2E}\log(2E/\varepsilon)}\right\},
$$
and choose $M_\eta$ so that
$$
\begin{aligned}
 2\eta_\infty\mathcal H_{\mathcal{L}}(\rho_*,E)&\le1,\\
 2\eta_\infty\mathcal J(\rho_*)^2&\le1,\\
 2\eta_\infty E\mathcal H_f(\rho_*)
 &\le\frac{\sqrt\varepsilon}{32},\\
 4\eta_\infty\sqrt E\,\mathcal J(\rho_*)
 &\le\frac{\rho_*}{10}.
\end{aligned}
$$
Then the exact simultaneous gradient-descent trajectory satisfies
$$
 \min_{1\le m\le N+1}\mathcal{L}(\vartheta_m)\le\varepsilon,
 \qquad
 N=\left\lceil\frac4{\eta_\infty n\mu}
       \log\left(\frac {2E}\varepsilon\right)\right\rceil.
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Initialized spatial-capture adapter | `initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent` | [InitializationPostKickScheduledSpatialCapture.lean](MMNNTrain/Initialization/EntryKick/Schedules/InitializationPostKickScheduledSpatialCapture.lean) |
| Deterministic spatial-capture proof | `ScheduledMMNNRun.firstHit_geometric_of_readableShell` | [ScheduledFixedFilterSpatialCapture.lean](MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `thm: post entry closure`.

### 29. Final scalar compatibility check

Mathematical statement:

Let $\ell_n=\log n$.  Make the explicit choices
$$
\begin{aligned}
 Q&:=\frac32(\zeta+K_{\rm eff})+\delta_{\rm exp},\\
 \lambda&:=
 \max\left\{\zeta+K_{\rm tgt}+\delta_{\rm exp},
             \ 2K_{\rm sh}+\frac12+\delta_{\rm exp}\right\}.
\end{aligned}
$$
These are exactly the sufficient entry conditions
(eq: entry Q check) and (eq: entry lambda check).
Next define
$$
 K_{\rm anc}:=\max\{1,\lambda\}.
$$
The anchor bound satisfies
$L_1\le2c_D\ell_n^{K_{\rm anc}}\sqrt{\log\ell_n}$ for $n\ge n_0$.
All conditions in
(eq: terminal deterministic tests)--(eq: terminal step tests)
hold for the remaining explicit choices
$$
\begin{aligned}
 R&:=4K_{\rm anc}+3Q+3\lambda+\zeta+\delta_{\rm exp},
 \\
 M_\eta&:=2K_{\rm anc}+\delta_{\rm exp}.

\end{aligned}
$$
The iteration horizon then obeys
$$
 N\le(\log n)^{M_T},
 \qquad M_T:=M_\eta+Q+\lambda+\delta_{\rm exp}.
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Selected-schedule capture assembly | `eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry` | [InitializationSelectedTA1ScheduledCapture.lean](MMNNTrain/Initialization/Trajectory/InitializationSelectedTA1ScheduledCapture.lean) |
| Selected regularity-envelope adapter | `eventually_selectedTA1_regularities_of_field_caps` | [InitializationSelectedTA1RegularityEnvelopeBounds.lean](MMNNTrain/Initialization/Trajectory/InitializationSelectedTA1RegularityEnvelopeBounds.lean) |
| Hyperparameter compatibility scaffold | `selectedTimeExponent_pos` | [ExponentLedger.lean](MMNNTrain/Dynamics/Schedules/ExponentLedger.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: final scalar check`.

### 30. Capture after hyperparameter selection

Mathematical statement:

Fix $\zeta,D>0$.  Suppose the event in
Proposition~(prop: entry package) and the uniform events in
Lemmas~(lem: S op), (lem: net), (lem: row fourth), and
(lem: T A_1) hold.  Choose $Q,\lambda,R,M_\eta,M_T$ in the order
and with the values in
(eq: final entry checklist),
(eq: final R inequality),
(eq: final Meta inequality), and
(eq: final time inequality).  Then, for all sufficiently large
$n$,
$$
 \min_{0\le m\le(\log n)^{M_T}}\mathcal{L}(\vartheta_m)\le\varepsilon.
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Actual-initialization event and probability assembly | `eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate` | [InitializationPostKickExactKickPhysicalShell.lean](MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean) |
| Selected-schedule capture assembly | `eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry` | [InitializationSelectedTA1ScheduledCapture.lean](MMNNTrain/Initialization/Trajectory/InitializationSelectedTA1ScheduledCapture.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `thm: scalar capture`.

### 31. Three operator facts

Mathematical statement:

Let $T:H_1\to H_2$ be bounded between Hilbert spaces.  Then
$$
 \|T\|_{\rm op}^2
 =\|T^*T\|_{\rm op}=\|TT^*\|_{\rm op},
 \qquad T^{**}=T
$$
under the canonical identification of a Hilbert space with its dual.
If $A,B\succeq0$, then
$$
 \|A^{1/2}-B^{1/2}\|_{\rm op}
 \le\|A-B\|_{\rm op}^{1/2}.
$$
In particular, $A^{1/2}-B^{1/2}$ is self-adjoint.

Lean correspondence:

The standard adjoint and norm identities are already in Mathlib and should
be reused rather than reimplemented:

| Mathematical fact | Lean declaration | File |
| --- | --- | --- |
| The squared operator norm equals the norm of the adjoint composition | `ContinuousLinearMap.norm_adjoint_comp_self` | `Mathlib/Analysis/InnerProductSpace/Adjoint.lean` |
| The double adjoint equals the original bounded operator | `ContinuousLinearMap.adjoint_adjoint` | `Mathlib/Analysis/InnerProductSpace/Adjoint.lean` |

No individually audited full-statement declaration covering the additional
square-root Holder estimate is identified here. In particular, the
inverse-order theorem in `RealHilbertRidgeOrder.lean` and
the rational-filter theorem in `PositiveRidgeLowFilter.lean` do not establish
the displayed square-root Holder inequality, so they are not presented as
corresponding proofs of this lemma.

Secondary manuscript reference: `lem: operator facts`.

### 32. Gaussian quadratic concentration

Mathematical statement:

Let $Y$ be a centered Gaussian element of a real Hilbert space with
positive trace-class covariance $\Sigma$.  Then, for every $x>0$,
$$
 \mathbb{P}\left\{\|Y\|^2>
 {\rm tr}\,\Sigma
 +2\sqrt{\|\Sigma\|_{\rm op}({\rm tr}\,\Sigma)x}
 +2\|\Sigma\|_{\rm op}x\right\}\le e^{-x}.
$$
The estimate remains valid conditionally whenever $\Sigma$ is
measurable with respect to the conditioning sigma-field and the
conditional law of $Y$ is centered Gaussian with covariance $\Sigma$.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Scalar Gaussian quadratic Laplace identity only; not a standalone proof of the general Hilbert-covariance theorem. | `integral_exp_mul_sq_div_two_gaussianReal_zero` | [GaussianQuadraticLaplace.lean](MMNNTrain/Scaffold/Probability/Gaussian/GaussianQuadraticLaplace.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: gaussian quadratic concentration`.

### 33. Uniform Gaussian small ball over a finite-dimensional chart

Mathematical statement:

Let $(\mathcal T,d)$ be compact and suppose that, for $0<h\le1$,
$$
 N(\mathcal T,d,h)\le C_{\mathcal T}h^{-d_0}.
$$
Let $(Y_t)_{t\in\mathcal T}$ be a separable measurable family of
Gaussian random elements of a Hilbert space, with arbitrary means.
Assume that the covariance of every
$Y_t$ has at least $q_0$ eigenvalues not smaller than $\sigma^2>0$.
Suppose also that, on an event $\Omega_L$,
$$
 \|Y_t-Y_s\|\le Ld(t,s),
 \qquad s,t\in\mathcal T,
 \qquad L\ge1,
$$
and write $p_L=\mathbb{P}(\Omega_L^c)$.  Then, for $0<u\le1$,
$$
 \mathbb{P}\left\{\inf_{t\in\mathcal T}\|Y_t\|\le u\right\}
 \le p_L+C(q_0,d_0)C_{\mathcal T}
      L^{d_0}\sigma^{-q_0}u^{q_0-d_0}.
$$
In particular, a five-dimensional Gaussian marginal over a
two-dimensional chart gives a cubic small-ball factor.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Finite-net fifth-margin transfer; requires the covering and covariance margin. Not the entire arbitrary-chart theorem. | `measure_exists_norm_le_of_hilbertGaussian_fifthMargin_of_finite_net` | [GaussianFiniteNetHilbertSmallBall.lean](MMNNTrain/Scaffold/Probability/SmallBall/GaussianFiniteNetHilbertSmallBall.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: uniform gaussian small ball`.

### 34. Characteristic function of an outer Gaussian row

Mathematical statement:

Let $W \sim \mathcal{N}(0, (3r)^{-1} I_r)$, then for any $z\in\mathbb{R}^r$,
    $$\Phi_r(z):= \mathbb{E}[e^{i W \cdot z}] = \exp\left( {-\frac{\|z\|^2}{6r}}\right) . $$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Conditional affine cosine characteristic identity for the actual outer row. | `initializationOuterWeightRowParametricLinearConditionalKernel_integral_cos_add` | [InitializationOuterWeightRowParametricGaussianPhase.lean](MMNNTrain/Initialization/Conditioning/OuterWeights/InitializationOuterWeightRowParametricGaussianPhase.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: Phi_r`.

### 35. Hilbert-space Bernstein inequality

Mathematical statement:

Let $(\mathscr{X}, \|\cdot\|)$ be a Hilbert space and $X_j\in \mathscr{X}$, $j\in[n]$ be independent random variables that $\mathbb{E}[X_j] = 0$, and
$$
        \sum_{j=1}^n \mathbb{E}\|X_j\|^p
        \le p! \sigma^2 L^{p-2}/2,
        \qquad p=2, 3,\cdots,
$$
    then, for every $x>0$,
$$
        \mathbb{P}\left(\left\|\sum_{j=1}^n X_j\right\|
        \ge \sqrt{2\sigma^2x}+2Lx\right) \le 2e^{-x}.
$$

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Reusable probability/concentration scaffold | `measureReal_norm_ge_le_of_cosh_mgf_bernstein` | [HilbertBernstein.lean](MMNNTrain/Scaffold/Probability/Concentration/HilbertBernstein.lean) |
| Reusable probability/concentration scaffold | `hilbertBernstein_coshNormSum_pi_integrable_and_bound` | [HilbertBernsteinProduct.lean](MMNNTrain/Scaffold/Probability/Concentration/HilbertBernsteinProduct.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: Bern`.

### 36. Gaussian row covariance

Mathematical statement:

Let $W_k\stackrel{\mathrm{iid}}{\sim} \mathcal{N}(0, \frac{{\rm Id}_r}{3r})$, $k\in[n]$.
     The covariance matrix
$$
        \Sigma = \frac{1}{n}\sum_{k=1}^n W_k W_{k}^{\top}
$$
    satisfies, for every $t>0$, that
$$
        \mathbb{P}\left[ \left\| \Sigma  \right\|_{\rm op} > \frac{1}{3r}\left( 1+  t + \sqrt{\frac{r}{n}} \right)^2 \right] \le 2  \exp(-\frac{nt^2}{2}).
$$

No individually audited full-statement declaration is identified in this index.
This is an explicit correspondence-audit gap, not a claim that the main theorem
has an additional hypothesis or that a similarly named module proves this lemma.

Secondary manuscript reference: `lem: gauss`.

### 37. Gaussian row covariance with a quadratic weight

Mathematical statement:

Let $W_k\stackrel{\mathrm{iid}}{\sim} \mathcal{N}(0, \frac{{\rm Id}_r}{3r})$, $k\in[n]$. The covariance matrix
$$
        \Sigma' = \frac{1}{n} \sum_{k=1}^n  \|W_k\|^2 W_k W_{k}^{\top} = \frac{1}{n}\sum_{k=1}^n W_k W_{k}^{\top} (W_k W_{k}^{\top})^{\top}
$$
    satisfies, for every $t>0$, that
$$
        \mathbb{P}\left[ \left\| \Sigma' \right\|_{\rm op} > \frac{5}{18r}\left( 1+  t + \sqrt{\frac{r}{n}} \right)^2\right] \le 2  \exp(-\frac{nt^2}{2}) + n \exp\left(-\frac{r}{4}\right).
$$

No individually audited full-statement declaration is identified in this index.
This is an explicit correspondence-audit gap, not a claim that the main theorem
has an additional hypothesis or that a similarly named module proves this lemma.

Secondary manuscript reference: `lem: gauss ii`.

### 38. Uniform directional fourth moment

Mathematical statement:

For every fixed $D>0$, if $r$ is a sufficiently large fixed power of
$\log n$, then with probability at least $1-n^{-D}$,
$$
 \sup_{\|u\|=1}\frac1n\sum_{k=1}^n(u^\top W_k)^4
 \le\frac2{r^2}.
$$
On the same event, $\max_k\|W_k\|\le1$ and
$\sum_k\|W_k\|^6\le n$.

No individually audited full-statement declaration is identified in this index.
This is an explicit correspondence-audit gap, not a claim that the main theorem
has an additional hypothesis or that a similarly named module proves this lemma.

Secondary manuscript reference: `lem: row fourth`.

### 39. Deterministic analytic curve net

Mathematical statement:

Fix $K_{\rm an},M,D>0$ and a nonnegative integer $N_0$.
For all sufficiently large $n$, the class $\mathfrak C_{\rm an}(K_{\rm an})$
has a deterministic $n^{-M}$ net $\mathcal{N}_{M,N_0}$ in the metric
$$
 d_{N_0}(\Theta,\widetilde\Theta)
 :=\max_{0\le j\le N_0}\sup_{x\in\mathcal{I}}
   \|\partial_x^j(\Theta-\widetilde\Theta)(x)\|,
$$
and
$$
 \log|\mathcal{N}_{M,N_0}|
 \le40(K_{\rm an}+M+N_0+D+2)^2
       r\frac{(\log n)^2}{\log\log n}.
$$
The centers may be chosen in the curve class, and the net is fixed
before $(W,B,A_0)$ are sampled.

Lean correspondence:

| Role / scope | Lean declaration | Owning file |
| --- | --- | --- |
| Taylor-degree entropy calibration, not by itself the complete deterministic covering lemma. | `analyticCurveNetTaylorDegree_entropy_scale` | [InitializationDeterministicAnalyticCurveNetCalibration.lean](MMNNTrain/Initialization/Compression/Taylor/InitializationDeterministicAnalyticCurveNetCalibration.lean) |

These entries are supporting estimates or adapters; their inclusion does not assert
that any one declaration proves the complete statement displayed above.

Secondary manuscript reference: `lem: analytic net`.

## Main-module navigation

These are the labeled main owners and their actual declaration entry points.
MMNN-specific proof support remains distinct from genuinely reusable scaffolding.

| Mathematical content / role | Lean entry | File |
| --- | --- | --- |
| Complete main theorem: For each confidence and accuracy exponent, target-independent schedules give actual GD first hitting with high probability, entry loss at most two, and pre-hit geometric decay. | `finiteWidthFirstHitting`<br>`sourceFiniteWidthLossMinimum_le_of_mem` | [FiniteWidthFirstHitting.lean](MMNNTrain/Paper/FiniteWidthFirstHitting.lean) |
| Paper-lemma owner: One scheduled event bounds the initial output bias, amplitude norm, and initial source residual with the stated logarithmic failure rate. | `eventually_initializationPaperInitialResidualLemma` | [InitializedResidual.lean](MMNNTrain/Paper/InitializedResidual.lean) |
| Paper-lemma owner: A common scheduled event bounds entry amplitude displacement, source-L2 response, and the response matrix norm over the analytic curve class. | `eventually_initializationPostKickTA1_paperLemma` | [EntryAmplitude.lean](MMNNTrain/Paper/EntryAmplitude.lean) |
| Paper-proposition estimates: Whole-ball Gaussian field and row-energy caps bound the Jacobian and network Hessian and assemble selected-schedule regularity estimates. | `eventually_initializedPostEntryRegularityBounds_on_trainableBall_of_selectedLedgerEvent` | [RegularityBall.lean](MMNNTrain/Paper/RegularityBall.lean) |
| Supporting estimates, not a claim of standalone full-lemma closure: Proves the literal simultaneous-kick identities and projected linear-plus-quadratic Gaussian tail estimates under explicit row and environment hypotheses. | `measureReal_exactScoreProjected_abs_gt_le_of_rowCovariance_rowFourth` | [ExactKick.lean](MMNNTrain/Paper/ExactKick.lean) |
| Supporting estimates, not a claim of standalone full-lemma closure: Proves point-kernel approximation and reference five-direction margins, and a fixed-fibre Gaussian small-ball bound given an adapted positive determinant. | `exists_measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_kernelAdapted_det_pos` | [SurrogateFiveNondegeneracy.lean](MMNNTrain/Paper/SurrogateFiveNondegeneracy.lean) |
| Paper-specific renewal proof step: Computes the weighted sine/cosine population cross-kernels and bounds them by an explicit renewal envelope. | `integral_outerFeatureRowPair_weighted_sin_cos_affine_covariance_abs_le_renewal_envelope` | [DeterministicTubeRenewal.lean](MMNNTrain/Paper/DeterministicTubeRenewal.lean) |
| Paper-specific renewal proof step: Packages three feature blocks into one source-pair L2 Hilbert row and proves centered finite-product tail and union estimates. | `measureReal_iUnion_norm_ge_le_deterministicTubeRenewalRowPairMeanCentered_pi` | [DeterministicTubeRenewalHilbertRow.lean](MMNNTrain/Paper/DeterministicTubeRenewalHilbertRow.lean) |
| Paper-specific renewal proof step: Applies Hilbert-row concentration on the existing analytic Taylor grid and transfers the grid event to first-kick curves. | `norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_score_and_initialCurveEnvelope` | [DeterministicTubeRenewalHilbertGrid.lean](MMNNTrain/Paper/DeterministicTubeRenewalHilbertGrid.lean) |
| Paper-specific renewal proof step: Extends finite-grid Hilbert renewal estimates to deterministic analytic sine curves with explicit approximation error. | `eventually_selectedTubeRenewalTubePopulationMargins` | [DeterministicTubeRenewalHilbertAnalyticClass.lean](MMNNTrain/Paper/DeterministicTubeRenewalHilbertAnalyticClass.lean) |
| Paper-specific moment, environment, or chord proof step: Converts exponential scalar tails to real-power moments and applies that conversion to fixed-section exact-kick coordinates. | `lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_rowCovariance_rowFourth` | [ExactKickUpperMoment.lean](MMNNTrain/Paper/ExactKickUpperMoment.lean) |
| Paper-specific moment, environment, or chord proof step: Specializes fixed-section coordinate moments to the one-hot test at the inverse-square-root-rank scale, with explicit row hypotheses. | `lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_scheduled_rowCovariance_rowFourth` | [ExactKickUpperMomentSchedule.lean](MMNNTrain/Paper/ExactKickUpperMomentSchedule.lean) |
| Paper-specific moment, environment, or chord proof step: The ceiling of log log n chooses a moment order; factorial and Markov bounds give an inverse-log coordinate tail. | `measure_exactKickCoordinate_abs_gt_scaled_logpow_le_of_moment` | [ExactKickUpperMomentLogTail.lean](MMNNTrain/Paper/ExactKickUpperMomentLogTail.lean) |
| Paper-specific moment, environment, or chord proof step: Schedules the residual, projected-row covariance, and row-fourth events required by the fixed-coordinate moment estimate. | `eventually_measureReal_exactKickUpperAmplitudeMomentGoodSampleEvent_compl_le` | [ExactKickUpperEnvironment.lean](MMNNTrain/Paper/ExactKickUpperEnvironment.lean) |
| Paper-specific moment, environment, or chord proof step: Defines and proves measurability of the non-amplitude environment conditions needed by the exact-kick moment estimate. | `measurableSet_exactKickUpperAmplitudeMomentGoodSampleEvent` | [ExactKickUpperEnvironmentConditional.lean](MMNNTrain/Paper/ExactKickUpperEnvironmentConditional.lean) |
| Paper-specific moment, environment, or chord proof step: Integrates fixed-environment derivative-coordinate moments over the unchanged amplitude law and then over good environments. | `lintegral_exactKickPointScoreIteratedDerivativeH10Coordinate_rpow_on_goodEnvironment_le` | [ExactKickPointH10EnvironmentMoment.lean](MMNNTrain/Paper/ExactKickPointH10EnvironmentMoment.lean) |
| Paper-specific moment, environment, or chord proof step: Coordinate moment bounds give a finite-union H10 failure estimate and then a compactified-chord failure estimate. | `measure_iUnion_exactKickChord_abs_gt_scaled_logpow_le_of_H10Moments` | [ExactKickPointH10FiniteUnion.lean](MMNNTrain/Paper/ExactKickPointH10FiniteUnion.lean) |
| Paper-specific moment, environment, or chord proof step: Aggregates derivative-section moments into the source-L2 H10 coordinate norm and the finite row Hilbert energy. | `lintegral_initialHiddenKickPointScoreH10RowEnergy_rpow_le` | [ExactKickPointH10Moment.lean](MMNNTrain/Paper/ExactKickPointH10Moment.lean) |
| Paper-specific moment, environment, or chord proof step: A scheduled coordinate H10 event controls chord envelopes and transfers them to frozen-reference covariance comparison bounds. | `eventually_measureReal_frozenReferenceCovarianceNorm_bad_le` | [ExactKickPointH10ChordSchedule.lean](MMNNTrain/Paper/ExactKickPointH10ChordSchedule.lean) |
| Paper-specific moment, environment, or chord proof step: Unions the good-environment coordinate derivative moment tails over the hidden coordinates and derivative starts. | `measure_iUnion_exactKickPointH10CoordinateDerivative_goodEnvironment_abs_gt_scaled_logpow_le` | [ExactKickPointH10GoodEnvironmentTail.lean](MMNNTrain/Paper/ExactKickPointH10GoodEnvironmentTail.lean) |
| Paper-specific moment, environment, or chord proof step: Identifies the H10 energies with measurable finite sums of parameterized source integrals on the unit-frequency event. | `measurable_initialHiddenKickPointScoreH10RowEnergy_on_unitFrequency` | [ExactKickPointH10Measurability.lean](MMNNTrain/Paper/ExactKickPointH10Measurability.lean) |
| Paper-specific moment, environment, or chord proof step: Combines the good-environment finite-union charge with its scheduled environment failure probability. | `eventually_measureReal_exactKickPointH10ScheduledTail_le` | [ExactKickPointH10ScheduledTail.lean](MMNNTrain/Paper/ExactKickPointH10ScheduledTail.lean) |
| Paper-specific moment, environment, or chord proof step: A source H10 norm controls the actual point-score divided difference and hence the Euclidean compactified-chord score. | `norm_initialHiddenKickCompactifiedChordScoreEuclideanVector_le_three_mul_pointH10RowEnergy` | [ExactKickPointH10ChordTail.lean](MMNNTrain/Paper/ExactKickPointH10ChordTail.lean) |
| Paper-specific moment, environment, or chord proof step: Lifts fixed-section derivative moments through the normalized source-L2 derivative norms into coordinate H10 moments. | `lintegral_initialHiddenKickPointScoreH10Coordinate_rpow_le` | [ExactKickPointH10CoordinateMoment.lean](MMNNTrain/Paper/ExactKickPointH10CoordinateMoment.lean) |
| Paper-specific grid or probability-ledger proof step: An H10 derivative bound transfers a finite source-grid point-score lower bound to the full source interval. | `exactKickPointH10Scheduled_pointScore_norm_le_of_not_mem_failureEvent` | [ExactKickPointScoreH10GridPromotion.lean](MMNNTrain/Paper/ExactKickPointScoreH10GridPromotion.lean) |
| Paper-specific grid or probability-ledger proof step: Combines the shared-energy and point-grid charges and supplies actual first-update correction and loss estimates. | `eventually_measureReal_actualFirstUpdateCorrection_bad_le_logTail_of_largeKickExponent` | [ExactKickPointScoreScheduledClosure.lean](MMNNTrain/Paper/ExactKickPointScoreScheduledClosure.lean) |
| Actual-initialization event and probability assembly: Assembles the actual first-kick derivative shell, empirical ridge and entry-loss estimates, and selected capture probability. | `eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate` | [InitializationPostKickExactKickPhysicalShell.lean](MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickExactKickPhysicalShell.lean) |
| Selected-schedule capture assembly: Selected scalar margins assemble scheduled net and amplitude events with actual entry control into least-hit geometric capture. | `eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry` | [InitializationSelectedTA1ScheduledCapture.lean](MMNNTrain/Initialization/Trajectory/InitializationSelectedTA1ScheduledCapture.lean) |
| Initialized spatial-capture adapter: The scheduled net and entry-amplitude events plus explicit entry control yield capture-or-PL, prefix half-descent, and a least-hit geometric bound. | `initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent` | [InitializationPostKickScheduledSpatialCapture.lean](MMNNTrain/Initialization/EntryKick/Schedules/InitializationPostKickScheduledSpatialCapture.lean) |
| Deterministic spatial-capture proof: Readable-shell spatial estimates imply candidate-step descent and capture, including a least hit and geometric loss decay. | `ScheduledMMNNRun.firstHit_geometric_of_readableShell` | [ScheduledFixedFilterSpatialCapture.lean](MMNNTrain/Dynamics/Schedules/ScheduledFixedFilterSpatialCapture.lean) |
| Stopped-prefix descent and least-hit scaffold: Local half-descent and PL before capture give a least epsilon hit, geometric prefix decay, and a weighted gradient-energy bound. | `ScheduledMMNNRun.firstHit_geometric_of_halfDescent_captureOrPL` | [StoppedTrajectoryPrefix.lean](MMNNTrain/Dynamics/StoppedPath/StoppedTrajectoryPrefix.lean) |
| Trajectory-to-capture scaffold: A trajectory satisfying the descent, stability, and PL conditions captures epsilon by the explicit paper horizon. | `TrajectoryConditions.captureBy_paperHorizon` | [Trajectory.lean](MMNNTrain/Dynamics/StoppedPath/Trajectory.lean) |
| MMNN-specific ball transport estimates: A whole-ball field event and row-energy bounds control hidden-block feature movement and normalized tangent-operator movement. | `initializedPostEntry_kernelMovement_le_of_scheduledRegularityBallEvent` | [InitializationPostKickMatrixFieldBallHiddenTransport.lean](MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickMatrixFieldBallHiddenTransport.lean) |
| Selected regularity-envelope adapter: Scheduled field caps imply the selected Jacobian and network-Hessian envelope bounds. | `eventually_selectedTA1_regularities_of_field_caps` | [InitializationSelectedTA1RegularityEnvelopeBounds.lean](MMNNTrain/Initialization/Trajectory/InitializationSelectedTA1RegularityEnvelopeBounds.lean) |
| Uniform synthesis paper estimates: Projected outer-row covariance bounds yield uniform pointwise and source-L2 synthesis norm estimates on a high-probability event. | `eventually_initializationUniformSynthesisBounds` | [InitializationUniformSynthesisBounds.lean](MMNNTrain/Initialization/Fields/Uniform/InitializationUniformSynthesisBounds.lean) |
| Shell effective-dimension estimates: Derivative-energy and covariance-shell bounds imply an equal-cell approximation bound and a ridge effective-dimension estimate. | `initializationPostFirstKick_readableEffectiveDimension_half_le_five_scale` | [InitializationPostKickReadableEffectiveDimension.lean](MMNNTrain/Initialization/EntryKick/Output/InitializationPostKickReadableEffectiveDimension.lean) |
| Parametrix-to-resolvent proof support: An approximate inverse with controlled norm and error gives a bound on the target resolvent quadratic form. | `resolvent_quadratic_le_of_parametrix_norm` | [TargetParametrixResolventTransfer.lean](MMNNTrain/Model/Target/TargetParametrixResolventTransfer.lean) |
| Empirical/population ridge proof support: Population parametrix control and empirical operator deviation imply quadratic positivity on the target L2 subspace. | `quadratic_lower_on_targetL2Subspace_of_populationParametrix_opNorm` | [TargetParametrixEmpiricalPopulationRidgeTransfer.lean](MMNNTrain/Model/Target/TargetParametrixEmpiricalPopulationRidgeTransfer.lean) |
| Model-coupled operator/filter helper: Defines a positive-ridge resolvent and low filter and proves resolvent quadratic estimates and complementary coercivity. | `positiveRidgeLowFilter_relative_complement_coercive` | [PositiveRidgeLowFilter.lean](MMNNTrain/Model/Operators/PositiveRidgeLowFilter.lean) |
| Reusable operator-order scaffold: A positive self-adjoint quadratic-form order reverses under supplied right inverses on a real Hilbert space. | `inner_rightInverse_le_of_quadratic_order` | [RealHilbertRidgeOrder.lean](MMNNTrain/Scaffold/OperatorTheory/Ridge/RealHilbertRidgeOrder.lean) |
| Fixed-filter residual-recursion scaffold: A fixed-filter residual recurrence is controlled by the accumulated commutator and forcing terms. | `finiteRangeSmoothSpectralMultiplier_residual_bound_of_drift_prefix` | [FixedEntryFilterResidualRecursion.lean](MMNNTrain/Dynamics/Descent/FixedEntryFilterResidualRecursion.lean) |
| Actual-run moving-drift proof support: Half-descent bounds the post-entry loss and residual; summing kernel movement bounds the moving-operator forcing. | `sum_movingOperatorForcing_le` | [ActualFixedFilterMovingDriftBudget.lean](MMNNTrain/Dynamics/Descent/ActualFixedFilterMovingDriftBudget.lean) |
| Hyperparameter compatibility scaffold: The selected logarithmic exponents satisfy positivity and the explicit scalar margin inequalities used downstream. | `selectedTimeExponent_pos` | [ExponentLedger.lean](MMNNTrain/Dynamics/Schedules/ExponentLedger.lean) |
| Actual-run measurability scaffold; no standalone manuscript label: At every finite time, the actual initialized GD iterate and its scalar loss are continuous functions of the initialization sample. | `continuous_initializedPopulationGradientRun_lossTrace` | [InitializedRunScalarContinuity.lean](MMNNTrain/Dynamics/StoppedPath/InitializedRunScalarContinuity.lean) |
| MMNN model-definition scaffold: Defines the sine-network output, its hidden curve, and the fixed and trainable parameter blocks. | `network` | [Architecture.lean](MMNNTrain/Model/Network/Architecture.lean) |
| MMNN initialization-definition scaffold: The finite product of the specified Gaussian and uniform marginal laws defines the actual initialization probability space. | `initializationProbabilitySpace` | [Initialization.lean](MMNNTrain/Model/Initialization/Initialization.lean) |
| Actual GD-definition scaffold: Population-gradient trajectories are defined recursively by the exact simultaneous step, with the actual initialized state as time zero. | `initializedPopulationGradientRun` | [InitializedRun.lean](MMNNTrain/Model/Network/InitializedRun.lean) |
| Target and loss-definition scaffold: The source measure is normalized Lebesgue measure on [-1,1]; the population loss is the squared residual norm of a real trigonometric target. | `populationLoss` | [PopulationLoss.lean](MMNNTrain/Model/Calculus/PopulationLoss.lean) |
| Schedule-definition scaffold: Defines the first-kick and late rates and proves the scheduled post-entry learning-rate comparisons. | `etaKick`<br>`etaInfinity` | [ScheduleParameters.lean](MMNNTrain/Dynamics/Schedules/ScheduleParameters.lean) |

## Reusable scaffold folders

| Subject | Mathematical content | Lean entry | File |
| --- | --- | --- | --- |
| Probability / concentration | A cosh-MGF bound implies the Bernstein square-root-plus-linear tail; the MGF remains an explicit hypothesis | `measureReal_norm_ge_le_of_cosh_mgf_bernstein` | [HilbertBernstein.lean](MMNNTrain/Scaffold/Probability/Concentration/HilbertBernstein.lean) |
| Probability / concentration | A one-coordinate cosh integral inequality iterates over a finite product of independent laws | `hilbertBernstein_coshNormSum_pi_integrable_and_bound` | [HilbertBernsteinProduct.lean](MMNNTrain/Scaffold/Probability/Concentration/HilbertBernsteinProduct.lean) |
| Analysis / inequalities | For nonnegative coordinates and p ≥ 2, the pth power of their Euclidean norm is bounded by card^(p/2−1) times the sum of coordinate pth powers | `sqrt_sum_sq_rpow_le_card_mul_sum_rpow` | [FiniteHilbertRpow.lean](MMNNTrain/Scaffold/Analysis/Inequalities/FiniteHilbertRpow.lean) |

All retained modules are now classified by mathematical use into subject folders.
Public declaration names are unchanged. Direct importers and the source audit
follow the new paths; no compatibility shim modules were added. Three companion
modules were merged into existing owners, leaving 1,695 modules.
See [README.md](README.md) and
[the complete ownership manifest](docs/LEAN_MODULE_MANIFEST.json).

The correspondence describes preserved mathematical declarations. Verification
of their newly relocated modules is tracked in
[the file-gate report](docs/LEAN_REORGANIZATION_VERIFICATION.json);
earlier successful builds do not certify the new module paths.
