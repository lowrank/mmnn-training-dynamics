import MMNNTrain.Paper.ExactKickPointH10ChordTail
import MMNNTrain.Paper.ExactKickPointH10Moment
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeFrequencySupport
import MMNNTrain.Initialization.Fields.Score.InitializationExactScoreProjectionMeasurability
import MMNNTrain.Model.Network.InitialFeatureEnvironmentMeasurability
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenResponseL2Fields
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreAmplitudePolynomialIntegrability
import MMNNTrain.Model.Analysis.CompactifiedChartH3Embedding
import Mathlib.MeasureTheory.Integral.Prod

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: Identifies the H10 energies with measurable finite sums of parameterized
source integrals on the unit-frequency event.
Lean entry: `measurable_initialHiddenKickPointScoreH10RowEnergy_on_unitFrequency`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Measurability of the exact-kick `H^10` row energy

The H10 norm in the point-score module is defined on the unit-frequency
environment event, where the differentiated-kernel domination theorem gives
the required smoothness.  This file identifies that norm with a measurable
finite sum of parameterized source integrals, which is the form needed for
conditioning on the non-amplitude environment and applying Fubini.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The canonical fixed-parameter block associated with a non-amplitude
environment, obtained by inserting zero in the physical output-amplitude
coordinates. -/
def exactKickH10FixedFromEnvironment {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) : FixedParameters n r :=
  nonAmplitudeEnvironmentZeroAmplitudeFixed e

private theorem exactKickH10FixedFromEnvironment_eq_lift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    exactKickH10FixedFromEnvironment e =
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1 := by
  change (decodeInitialization
      (nonAmplitudeEnvironmentAmplitudeLift n r e (fun _ ↦ 0))).1 =
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
  exact (decodeInitialization_fixed_eq_nonAmplitudeEnvironmentLift e
    (nonAmplitudeEnvironmentAmplitudeLift n r e (fun _ ↦ 0))
    (nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentAmplitudeLift e
      (fun _ ↦ 0)).symm).symm

/-- The canonical H10 fixed block is the literal decoded fixed block of any
sample exposing the same non-amplitude environment. -/
theorem exactKickH10FixedFromEnvironment_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    exactKickH10FixedFromEnvironment (nonAmplitudeEnvironmentTuple n r z) =
      (decodeInitialization z).1 := by
  rw [exactKickH10FixedFromEnvironment_eq_lift]
  exact decodeInitialization_fixed_eq_nonAmplitudeEnvironmentLift _ z rfl

private theorem exactKickH10InnerFeature_eq_environment
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (j : Fin n) (x : ℝ) :
    innerFeature (exactKickH10FixedFromEnvironment e) j x =
      initialInnerFeatureFromEnvironment e j x := by
  rw [exactKickH10FixedFromEnvironment_eq_lift]
  calc
    innerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1 j x =
        initialInnerFeatureFromEnvironment
          (nonAmplitudeEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) j x :=
      (initialInnerFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
        (nonAmplitudeEnvironmentLift n r e) j x).symm
    _ = initialInnerFeatureFromEnvironment e j x := by
      rw [nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]

private theorem measurable_exactKickH10RightSourceMap
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] :
    Measurable (fun p : (α × β) × γ ↦ (p.1.1, p.2)) := by
  exact (measurable_fst.comp measurable_fst).prodMk measurable_snd

private theorem measurable_exactKickH10InnerFeatureLeft
    {n r : ℕ} (j : Fin n) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialInnerFeatureFromEnvironment p.1.1 j p.1.2) := by
  exact (continuous_uncurry_initialInnerFeatureFromEnvironment j).measurable.comp
    measurable_fst

private theorem measurable_exactKickH10InnerFeatureRight
    {n r : ℕ} (j : Fin n) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialInnerFeatureFromEnvironment p.1.1 j p.2) := by
  change Measurable
    ((fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      initialInnerFeatureFromEnvironment ex.1 j ex.2) ∘
      fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦ (p.1.1, p.2))
  exact (continuous_uncurry_initialInnerFeatureFromEnvironment j).measurable.comp
    measurable_exactKickH10RightSourceMap

private theorem measurable_exactKickH10FixedInnerFrequency
    {n r : ℕ} (j : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (exactKickH10FixedFromEnvironment e).innerFrequency j) := by
  have hEq : (fun e : NonAmplitudeEnvironment n r ↦
      (exactKickH10FixedFromEnvironment e).innerFrequency j) =
      fun e ↦ e ⟨.innerFrequency j, by simp [initializationOutputAmplitudeCoordinates]⟩ := by
    funext e
    rfl
  rw [hEq]
  exact measurable_pi_apply _

private theorem measurable_exactKickH10FixedInnerPhase
    {n r : ℕ} (j : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (exactKickH10FixedFromEnvironment e).innerPhase j) := by
  have hEq : (fun e : NonAmplitudeEnvironment n r ↦
      (exactKickH10FixedFromEnvironment e).innerPhase j) =
      fun e ↦ e ⟨.innerPhase j, by simp [initializationOutputAmplitudeCoordinates]⟩ := by
    funext e
    rfl
  rw [hEq]
  exact measurable_pi_apply _

private theorem measurable_uncurry_exactKickH10InnerFeatureDerivativeJet
    {n r : ℕ} (j : Fin n) (q : ℕ) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      innerFeatureDerivativeJet (exactKickH10FixedFromEnvironment ex.1) j q ex.2) := by
  have hw := measurable_exactKickH10FixedInnerFrequency (r := r) j
  have hb := measurable_exactKickH10FixedInnerPhase (r := r) j
  have hw' : Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      (exactKickH10FixedFromEnvironment ex.1).innerFrequency j) :=
    hw.comp measurable_fst
  have hb' : Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      (exactKickH10FixedFromEnvironment ex.1).innerPhase j) :=
    hb.comp measurable_fst
  have harg : Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      (exactKickH10FixedFromEnvironment ex.1).innerFrequency j * ex.2 +
        (exactKickH10FixedFromEnvironment ex.1).innerPhase j) :=
    (hw'.mul measurable_snd).add hb'
  have hsin : Continuous (fun x : ℝ ↦ iteratedDeriv q Real.sin x) :=
    (Real.differentiable_iteratedDeriv_sin q).continuous
  exact hw'.pow_const q |>.mul (hsin.measurable.comp harg)

private theorem exactKickH10KernelDerivative_zero_eval
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (x y : ℝ) :
    initialKickKernelIteratedDerivative (exactKickH10FixedFromEnvironment e) 0 x y =
      (1 / (n : ℝ)) *
        (1 + ∑ j, initialInnerFeatureFromEnvironment e j x *
          initialInnerFeatureFromEnvironment e j y) := by
  simp only [initialKickKernelIteratedDerivative, iteratedDeriv_zero,
    innerKernel, innerKernelNumerator, exactKickH10InnerFeature_eq_environment]

private theorem exactKickH10KernelDerivative_pos_eval
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) {q : ℕ} (hq : 0 < q)
    (x y : ℝ) :
    initialKickKernelIteratedDerivative (exactKickH10FixedFromEnvironment e) q x y =
      (1 / (n : ℝ)) * ∑ j,
        innerFeatureDerivativeJet (exactKickH10FixedFromEnvironment e) j q x *
          initialInnerFeatureFromEnvironment e j y := by
  rw [initialKickKernelIteratedDerivative_eq_sum
    (exactKickH10FixedFromEnvironment e) hq x y]
  exact congrArg (fun t : ℝ ↦ (1 / (n : ℝ)) * t)
    (Finset.sum_congr rfl fun j _ ↦ by
      rw [exactKickH10InnerFeature_eq_environment])

private theorem measurable_uncurry_exactKickH10KernelDerivative_zero
    {n r : ℕ} :
    Measurable (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialKickKernelIteratedDerivative
        (exactKickH10FixedFromEnvironment p.1.1) 0 p.1.2 p.2) := by
  have hEq : (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialKickKernelIteratedDerivative
        (exactKickH10FixedFromEnvironment p.1.1) 0 p.1.2 p.2) =
      fun p ↦ (1 / (n : ℝ)) *
        (1 + ∑ j, initialInnerFeatureFromEnvironment p.1.1 j p.1.2 *
          initialInnerFeatureFromEnvironment p.1.1 j p.2) := by
    funext p
    exact exactKickH10KernelDerivative_zero_eval p.1.1 p.1.2 p.2
  rw [hEq]
  apply measurable_const.mul
  apply Measurable.add measurable_const
  apply Finset.measurable_sum
  intro j hj
  exact (measurable_exactKickH10InnerFeatureLeft j).mul
    (measurable_exactKickH10InnerFeatureRight j)

private theorem measurable_uncurry_exactKickH10KernelDerivative_pos
    {n r : ℕ} (q : ℕ) (hq : 0 < q) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialKickKernelIteratedDerivative
        (exactKickH10FixedFromEnvironment p.1.1) q p.1.2 p.2) := by
  have hEq : (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialKickKernelIteratedDerivative
        (exactKickH10FixedFromEnvironment p.1.1) q p.1.2 p.2) =
      fun p ↦ (1 / (n : ℝ)) * ∑ j,
        innerFeatureDerivativeJet (exactKickH10FixedFromEnvironment p.1.1) j q p.1.2 *
          initialInnerFeatureFromEnvironment p.1.1 j p.2 := by
    funext p
    exact exactKickH10KernelDerivative_pos_eval p.1.1 hq p.1.2 p.2
  rw [hEq]
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro j hj
  have hjet : Measurable (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      innerFeatureDerivativeJet
        (exactKickH10FixedFromEnvironment p.1.1) j q p.1.2) := by
    exact (measurable_uncurry_exactKickH10InnerFeatureDerivativeJet j q).comp
      measurable_fst
  exact hjet.mul (measurable_exactKickH10InnerFeatureRight j)

private theorem measurable_uncurry_exactKickH10KernelDerivative
    {n r : ℕ} (q : ℕ) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialKickKernelIteratedDerivative
        (exactKickH10FixedFromEnvironment p.1.1) q p.1.2 p.2) := by
  by_cases hq : q = 0
  · subst q
    exact measurable_uncurry_exactKickH10KernelDerivative_zero
  · exact measurable_uncurry_exactKickH10KernelDerivative_pos q
      (Nat.pos_of_ne_zero hq)

private theorem measurable_exactKickH10ResidualRight
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Continuous target) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialResidualOffset p.1.1 target p.2) := by
  have hresidual : Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      initialResidualOffset ex.1 target ex.2) := by
    unfold initialResidualOffset
    exact (measurable_initialOutputBiasFromEnvironment.comp measurable_fst).sub
      (htarget.measurable.comp measurable_snd)
  change Measurable
    ((fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      initialResidualOffset ex.1 target ex.2) ∘
      fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦ (p.1.1, p.2))
  exact hresidual.comp (measurable_exactKickH10RightSourceMap
    (α := NonAmplitudeEnvironment n r) (β := ℝ) (γ := ℝ))

private theorem measurable_exactKickH10ResponseRight
    {n r : ℕ} (l : Fin n) (i : Fin r) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialHiddenResponseFeature p.1.1 l i p.2) := by
  change Measurable
    ((fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      initialHiddenResponseFeature ex.1 l i ex.2) ∘
      fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦ (p.1.1, p.2))
  exact (measurable_uncurry_initialHiddenResponseFeature l i).comp
    (measurable_exactKickH10RightSourceMap
      (α := NonAmplitudeEnvironment n r) (β := ℝ) (γ := ℝ))

private theorem measurable_exactKickH10OuterFeatureRight
    {n r : ℕ} (k : Fin n) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialOuterFeatureFromEnvironment p.1.1 k p.2) := by
  change Measurable
    ((fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      initialOuterFeatureFromEnvironment ex.1 k ex.2) ∘
      fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦ (p.1.1, p.2))
  exact (measurable_uncurry_initialOuterFeatureFromEnvironment k).comp
    (measurable_exactKickH10RightSourceMap
      (α := NonAmplitudeEnvironment n r) (β := ℝ) (γ := ℝ))

private theorem continuous_exactKickH10KernelDerivativeRight
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (q : ℕ) (x : ℝ) :
    Continuous (fun y : ℝ ↦
      initialKickKernelIteratedDerivative (exactKickH10FixedFromEnvironment e) q x y) := by
  have hjoint := continuous_initialKickKernelIteratedDerivative_joint
    (exactKickH10FixedFromEnvironment e) q
  have hchart : Continuous (fun y : ℝ ↦ (x, y)) :=
    continuous_const.prodMk continuous_id
  change Continuous
    ((fun xy : ℝ × ℝ ↦ initialKickKernelIteratedDerivative
        (exactKickH10FixedFromEnvironment e) q xy.1 xy.2) ∘
      fun y : ℝ ↦ (x, y))
  exact hjoint.comp hchart

private theorem measurable_exactKickH10LinearIntegrand_joint
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Continuous target)
    (i : Fin r) (l : Fin n) (q : ℕ) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialResidualOffset p.1.1 target p.2 *
        initialHiddenResponseFeature p.1.1 l i p.2 *
          initialKickKernelIteratedDerivative
            (exactKickH10FixedFromEnvironment p.1.1) q p.1.2 p.2) := by
  have hkernel := measurable_uncurry_exactKickH10KernelDerivative (n := n) (r := r) q
  have hresponse := measurable_exactKickH10ResponseRight
    (n := n) (r := r) l i
  have hresidual' := measurable_exactKickH10ResidualRight
    (n := n) (r := r) target htarget
  have hkernel' : Measurable
      (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
        initialKickKernelIteratedDerivative
          (exactKickH10FixedFromEnvironment p.1.1) q p.1.2 p.2) := hkernel
  exact (hresidual'.mul hresponse).mul hkernel'

private theorem measurable_exactKickH10LinearCoefficient_joint
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Continuous target)
    (i : Fin r) (l : Fin n) (q : ℕ) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      initialHiddenKickScoreLinearCoefficient ex.1 target
        (fun y ↦ initialKickKernelIteratedDerivative
          (exactKickH10FixedFromEnvironment ex.1) q ex.2 y) i l) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  unfold initialHiddenKickScoreLinearCoefficient
  have hintegrand := measurable_exactKickH10LinearIntegrand_joint target htarget i l q
  exact hintegrand.stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_exactKickH10QuadraticIntegrand_joint
    {n r : ℕ} (i : Fin r) (k l : Fin n) (q : ℕ) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
      initialOuterFeatureFromEnvironment p.1.1 k p.2 *
        initialHiddenResponseFeature p.1.1 l i p.2 *
          initialKickKernelIteratedDerivative
            (exactKickH10FixedFromEnvironment p.1.1) q p.1.2 p.2) := by
  have hkernel := measurable_uncurry_exactKickH10KernelDerivative (n := n) (r := r) q
  have houter := measurable_exactKickH10OuterFeatureRight (n := n) (r := r) k
  have hresponse := measurable_exactKickH10ResponseRight
    (n := n) (r := r) l i
  have hkernel' : Measurable
      (fun p : (NonAmplitudeEnvironment n r × ℝ) × ℝ ↦
        initialKickKernelIteratedDerivative
          (exactKickH10FixedFromEnvironment p.1.1) q p.1.2 p.2) := hkernel
  exact (houter.mul hresponse).mul hkernel'

private theorem measurable_exactKickH10QuadraticCoefficient_joint
    {n r : ℕ} (i : Fin r) (k l : Fin n) (q : ℕ) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      initialHiddenKickScoreQuadraticCoefficient ex.1
        (fun y ↦ initialKickKernelIteratedDerivative
          (exactKickH10FixedFromEnvironment ex.1) q ex.2 y) i k l) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  unfold initialHiddenKickScoreQuadraticCoefficient
  have hintegrand := measurable_exactKickH10QuadraticIntegrand_joint i k l q
  exact hintegrand.stronglyMeasurable.integral_prod_right'.measurable

private theorem exactKickH10PointScoreDerivative_eq_amplitudePolynomial
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (i : Fin r) (q : ℕ) (x : ℝ)
    (htarget : Continuous target) :
    initialHiddenKickPointScoreIteratedDerivative e target a
        (exactKickH10FixedFromEnvironment e) i q x =
      (∑ l, a l * initialHiddenKickScoreLinearCoefficient e target
        (fun y ↦ initialKickKernelIteratedDerivative
          (exactKickH10FixedFromEnvironment e) q x y) i l) +
      ∑ k, ∑ l, a k * a l * initialHiddenKickScoreQuadraticCoefficient e
        (fun y ↦ initialKickKernelIteratedDerivative
          (exactKickH10FixedFromEnvironment e) q x y) i k l := by
  change initialHiddenKickScore e target a
      (fun y ↦ initialKickKernelIteratedDerivative
        (exactKickH10FixedFromEnvironment e) q x y) i = _
  have hkernelContinuous := continuous_exactKickH10KernelDerivativeRight e q x
  exact initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous
    e target a
    (fun y ↦ initialKickKernelIteratedDerivative
      (exactKickH10FixedFromEnvironment e) q x y) i htarget hkernelContinuous

private theorem measurable_exactKickH10PointScoreLinearPolynomial
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Continuous target)
    (i : Fin r) (q : ℕ) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
      ∑ l, p.1.2 l * initialHiddenKickScoreLinearCoefficient p.1.1 target
        (fun y ↦ initialKickKernelIteratedDerivative
          (exactKickH10FixedFromEnvironment p.1.1) q p.2 y) i l) := by
  let henvx : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ →
      NonAmplitudeEnvironment n r × ℝ := fun p ↦ (p.1.1, p.2)
  have henvx_meas : Measurable henvx :=
    measurable_exactKickH10RightSourceMap
      (α := NonAmplitudeEnvironment n r) (β := Fin n → ℝ) (γ := ℝ)
  have hamp (k : Fin n) :
      Measurable (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
        p.1.2 k) := (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
  apply Finset.measurable_sum
  intro l hl
  exact (hamp l).mul
    ((measurable_exactKickH10LinearCoefficient_joint
      (n := n) (r := r) target htarget i l q).comp
      henvx_meas)

@[irreducible]
private def exactKickH10QuadraticCoefficientScoreSpace
    {n r : ℕ} (i : Fin r) (q : ℕ) (k l : Fin n) :
    ((NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ) → ℝ :=
  (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
    initialHiddenKickScoreQuadraticCoefficient ex.1
      (fun y ↦ initialKickKernelIteratedDerivative
        (exactKickH10FixedFromEnvironment ex.1) q ex.2 y) i k l) ∘
    (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
      (p.1.1, p.2))

private theorem exactKickH10QuadraticCoefficientScoreSpace_apply
    {n r : ℕ} (i : Fin r) (q : ℕ) (k l : Fin n)
    (p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ) :
    exactKickH10QuadraticCoefficientScoreSpace i q k l p =
      initialHiddenKickScoreQuadraticCoefficient p.1.1
        (fun y ↦ initialKickKernelIteratedDerivative
          (exactKickH10FixedFromEnvironment p.1.1) q p.2 y) i k l := by
  unfold exactKickH10QuadraticCoefficientScoreSpace <;> rfl

private theorem measurable_exactKickH10QuadraticCoefficientOnScoreSpace
    {n r : ℕ} (i : Fin r) (q : ℕ) (k l : Fin n) :
    Measurable (exactKickH10QuadraticCoefficientScoreSpace i q k l) := by
  unfold exactKickH10QuadraticCoefficientScoreSpace
  exact (measurable_exactKickH10QuadraticCoefficient_joint
    (n := n) (r := r) i k l q).comp
      (measurable_exactKickH10RightSourceMap
        (α := NonAmplitudeEnvironment n r) (β := Fin n → ℝ) (γ := ℝ))

private theorem measurable_exactKickH10AmplitudeCoordinate
    {n r : ℕ} (k : Fin n) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
      p.1.2 k) := by
  exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)

private theorem measurable_exactKickH10QuadraticMonomialOnScoreSpace
    {n r : ℕ} (i : Fin r) (q : ℕ) (k l : Fin n) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
      p.1.2 k * p.1.2 l *
        initialHiddenKickScoreQuadraticCoefficient p.1.1
          (fun y ↦ initialKickKernelIteratedDerivative
            (exactKickH10FixedFromEnvironment p.1.1) q p.2 y) i k l) := by
  have hmonomialEq :
      (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
        p.1.2 k * p.1.2 l *
          initialHiddenKickScoreQuadraticCoefficient p.1.1
            (fun y ↦ initialKickKernelIteratedDerivative
              (exactKickH10FixedFromEnvironment p.1.1) q p.2 y) i k l) =
      fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
        p.1.2 k * p.1.2 l *
        exactKickH10QuadraticCoefficientScoreSpace i q k l p := by
    funext p
    rw [← exactKickH10QuadraticCoefficientScoreSpace_apply i q k l p]
  rw [hmonomialEq]
  exact ((measurable_exactKickH10AmplitudeCoordinate (n := n) (r := r) k).mul
      (measurable_exactKickH10AmplitudeCoordinate (n := n) (r := r) l)).mul
    (measurable_exactKickH10QuadraticCoefficientOnScoreSpace
      (n := n) (r := r) i q k l)

private theorem measurable_exactKickH10PointScoreQuadraticPolynomialAtIndex
    {n r : ℕ} (i : Fin r) (q : ℕ) (k : Fin n) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
      ∑ l, p.1.2 k * p.1.2 l *
        initialHiddenKickScoreQuadraticCoefficient p.1.1
          (fun y ↦ initialKickKernelIteratedDerivative
            (exactKickH10FixedFromEnvironment p.1.1) q p.2 y) i k l) := by
  apply Finset.measurable_sum
  intro l hl
  exact measurable_exactKickH10QuadraticMonomialOnScoreSpace
    (n := n) (r := r) i q k l

private theorem measurable_exactKickH10PointScoreQuadraticPolynomial
    {n r : ℕ} (i : Fin r) (q : ℕ) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
      ∑ k, ∑ l, p.1.2 k * p.1.2 l *
        initialHiddenKickScoreQuadraticCoefficient p.1.1
          (fun y ↦ initialKickKernelIteratedDerivative
            (exactKickH10FixedFromEnvironment p.1.1) q p.2 y) i k l) := by
  apply Finset.measurable_sum
  intro k hk
  exact measurable_exactKickH10PointScoreQuadraticPolynomialAtIndex
    (n := n) (r := r) i q k

private theorem measurable_uncurry_exactKickH10PointScoreDerivative
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Continuous target)
    (i : Fin r) (q : ℕ) :
    Measurable (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
      initialHiddenKickPointScoreIteratedDerivative p.1.1 target p.1.2
        (exactKickH10FixedFromEnvironment p.1.1) i q p.2) := by
  have hlinear := measurable_exactKickH10PointScoreLinearPolynomial
    (n := n) (r := r) target htarget i q
  have hquadratic := measurable_exactKickH10PointScoreQuadraticPolynomial
    (n := n) (r := r) i q
  have hformula :
      (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
        initialHiddenKickPointScoreIteratedDerivative p.1.1 target p.1.2
          (exactKickH10FixedFromEnvironment p.1.1) i q p.2) =
      fun p ↦
        (∑ l, p.1.2 l * initialHiddenKickScoreLinearCoefficient p.1.1 target
          (fun y ↦ initialKickKernelIteratedDerivative
            (exactKickH10FixedFromEnvironment p.1.1) q p.2 y) i l) +
        ∑ k, ∑ l, p.1.2 k * p.1.2 l *
          initialHiddenKickScoreQuadraticCoefficient p.1.1
            (fun y ↦ initialKickKernelIteratedDerivative
              (exactKickH10FixedFromEnvironment p.1.1) q p.2 y) i k l := by
    funext p
    exact exactKickH10PointScoreDerivative_eq_amplitudePolynomial
      p.1.1 target p.1.2 i q p.2 htarget
  rw [hformula]
  exact hlinear.add hquadratic

/-- A globally measurable integral formula for the exact point-score H10 row
energy. It is used as an extension off the unit-frequency event; on that
event it agrees with `initialHiddenKickPointScoreH10RowEnergy`. -/
def exactKickPointScoreH10IntegratedEnergyFormula {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin r, ∑ m : Fin 11,
    ∫ x, (initialHiddenKickPointScoreIteratedDerivative e target a
      (exactKickH10FixedFromEnvironment e) i m.1 x) ^ 2 ∂normalizedIntervalMeasure)

/-- The integrated-energy formula is jointly measurable in the full exposed
environment and physical-amplitude coordinates. -/
theorem measurable_exactKickPointScoreH10IntegratedEnergyFormula
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Continuous target) :
    Measurable (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
      exactKickPointScoreH10IntegratedEnergyFormula ea.1 target ea.2) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hint (i : Fin r) (m : Fin 11) :
      Measurable (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
        ∫ x, (initialHiddenKickPointScoreIteratedDerivative ea.1 target ea.2
          (exactKickH10FixedFromEnvironment ea.1) i m.1 x) ^ 2
    ∂normalizedIntervalMeasure) := by
    have hderiv := measurable_uncurry_exactKickH10PointScoreDerivative
      (n := n) (r := r)
      target htarget i m.1
    have hsq : Measurable
        (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
          (initialHiddenKickPointScoreIteratedDerivative p.1.1 target p.1.2
            (exactKickH10FixedFromEnvironment p.1.1) i m.1 p.2) ^ 2) :=
      hderiv.pow_const 2
    exact hsq.stronglyMeasurable.integral_prod_right'.measurable
  have hsum : Measurable (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
      ∑ i : Fin r, ∑ m : Fin 11,
        ∫ x, (initialHiddenKickPointScoreIteratedDerivative ea.1 target ea.2
          (exactKickH10FixedFromEnvironment ea.1) i m.1 x) ^ 2
          ∂normalizedIntervalMeasure) := by
    apply Finset.measurable_sum
    intro i hi
    apply Finset.measurable_sum
    intro m hm
    exact hint i m
  exact Real.continuous_sqrt.measurable.comp hsum

/-- The integrated `H^10` energy for one hidden-coordinate derivative section,
defined globally as an extension of its smooth-core coordinate norm. -/
def exactKickPointScoreH10CoordinateIntegratedEnergyFormula {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (i : Fin r) (j : ℕ) : ℝ :=
  Real.sqrt (∑ q : Fin 11,
    ∫ x, (initialHiddenKickPointScoreIteratedDerivative e target a
      (exactKickH10FixedFromEnvironment e) i (j + q.1) x) ^ 2
      ∂normalizedIntervalMeasure)

/-- The coordinate integrated-energy extension is jointly measurable in the
environment and physical-amplitude parameters. -/
theorem measurable_exactKickPointScoreH10CoordinateIntegratedEnergyFormula
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Continuous target)
    (i : Fin r) (j : ℕ) :
    Measurable (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
      exactKickPointScoreH10CoordinateIntegratedEnergyFormula
        ea.1 target ea.2 i j) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hint (q : Fin 11) :
      Measurable (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
        ∫ x, (initialHiddenKickPointScoreIteratedDerivative ea.1 target ea.2
          (exactKickH10FixedFromEnvironment ea.1) i (j + q.1) x) ^ 2
          ∂normalizedIntervalMeasure) := by
    have hderiv := measurable_uncurry_exactKickH10PointScoreDerivative
      (n := n) (r := r) target htarget i (j + q.1)
    have hsq : Measurable
        (fun p : (NonAmplitudeEnvironment n r × (Fin n → ℝ)) × ℝ ↦
          (initialHiddenKickPointScoreIteratedDerivative p.1.1 target p.1.2
            (exactKickH10FixedFromEnvironment p.1.1) i (j + q.1) p.2) ^ 2) :=
      hderiv.pow_const 2
    exact hsq.stronglyMeasurable.integral_prod_right'.measurable
  have hsum : Measurable (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
      ∑ q : Fin 11,
        ∫ x, (initialHiddenKickPointScoreIteratedDerivative ea.1 target ea.2
          (exactKickH10FixedFromEnvironment ea.1) i (j + q.1) x) ^ 2
          ∂normalizedIntervalMeasure) := by
    apply Finset.measurable_sum
    intro q hq
    exact hint q
  exact Real.continuous_sqrt.measurable.comp hsum

private theorem norm_normalizedIntervalIteratedDerivL2_sq_eq_integral
    (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) (m : Fin 11) :
    ‖normalizedIntervalIteratedDerivL2 f hf m‖ ^ 2 =
      ∫ x, (iteratedDeriv m.1 f x) ^ 2 ∂normalizedIntervalMeasure := by
  have hmem := normalizedInterval_iteratedDeriv_memLpTwo f hf m
  have h := norm_toLp_sq_eq_integral_norm_sq_normalizedInterval
    (iteratedDeriv m.1 f) hmem
  simpa only [normalizedIntervalIteratedDerivL2, Real.norm_eq_abs, sq_abs] using h

private theorem exactKickH10IteratedDeriv_shift (j q : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv q (fun x ↦ iteratedDeriv j f x) = iteratedDeriv (j + q) f := by
  simp only [iteratedDeriv_eq_iterate]
  ext x
  rw [← Function.iterate_add_apply, Nat.add_comm q j]

private theorem initialHiddenKickPointScoreH10RowEnergy_sq_eq_integratedEnergy
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k,
      |(exactKickH10FixedFromEnvironment e).innerFrequency k| ≤ 1) :
    initialHiddenKickPointScoreH10RowEnergy e target a
        (exactKickH10FixedFromEnvironment e) htarget hn hfrequency ^ 2 =
      ∑ i : Fin r, ∑ m : Fin 11,
        ∫ x, (initialHiddenKickPointScoreIteratedDerivative e target a
          (exactKickH10FixedFromEnvironment e) i m.1 x) ^ 2
          ∂normalizedIntervalMeasure := by
  have hsumNonneg : 0 ≤ ∑ i : Fin r,
      (normalizedIntervalH10Norm
        (fun x ↦ initialHiddenKickPointScore e target a
          (exactKickH10FixedFromEnvironment e) x i)
        (contDiff_initialHiddenKickPointScore_ten e target a
          (exactKickH10FixedFromEnvironment e) i htarget hn hfrequency)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  unfold initialHiddenKickPointScoreH10RowEnergy
  rw [Real.sq_sqrt hsumNonneg]
  apply Finset.sum_congr rfl
  intro i hi
  rw [normalizedIntervalH10Norm_sq]
  apply Finset.sum_congr rfl
  intro m hm
  rw [norm_normalizedIntervalIteratedDerivL2_sq_eq_integral]
  have hderiv := iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
    e target a (exactKickH10FixedFromEnvironment e) i htarget hn hfrequency m.1
  rw [hderiv]

/-- On unit inner-frequency support, the smooth-core `H^10` row energy is
exactly the square root of its measurable finite sum of source integrals. -/
theorem initialHiddenKickPointScoreH10RowEnergy_eq_exactKickPointScoreH10IntegratedEnergyFormula
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k,
      |(exactKickH10FixedFromEnvironment e).innerFrequency k| ≤ 1) :
    initialHiddenKickPointScoreH10RowEnergy e target a
        (exactKickH10FixedFromEnvironment e) htarget hn hfrequency =
      exactKickPointScoreH10IntegratedEnergyFormula e target a := by
  have hsq := initialHiddenKickPointScoreH10RowEnergy_sq_eq_integratedEnergy
    e target a htarget hn hfrequency
  calc
    initialHiddenKickPointScoreH10RowEnergy e target a
        (exactKickH10FixedFromEnvironment e) htarget hn hfrequency =
      Real.sqrt
        (initialHiddenKickPointScoreH10RowEnergy e target a
          (exactKickH10FixedFromEnvironment e) htarget hn hfrequency ^ 2) := by
            symm
            exact Real.sqrt_sq (Real.sqrt_nonneg _)
    _ = Real.sqrt
        (∑ i : Fin r, ∑ m : Fin 11,
          ∫ x, (initialHiddenKickPointScoreIteratedDerivative e target a
            (exactKickH10FixedFromEnvironment e) i m.1 x) ^ 2
            ∂normalizedIntervalMeasure) := by rw [hsq]
    _ = exactKickPointScoreH10IntegratedEnergyFormula e target a := rfl

private theorem exactKickH10Lift_mem_allInnerFrequencyUnitEvent
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r) :
    nonAmplitudeEnvironmentLift n r e ∈ allInnerFrequencyUnitEvent n r := by
  change nonAmplitudeEnvironmentLift n r e ∈ allInnerFrequencyUnitEvent n r at he
  exact he

private theorem exactKickH10FixedFrequency_abs_le_one_of_event
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r) (k : Fin n) :
    |(exactKickH10FixedFromEnvironment e).innerFrequency k| ≤ 1 := by
  have hlift := exactKickH10Lift_mem_allInnerFrequencyUnitEvent e he
  have hfrequency := decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
    (nonAmplitudeEnvironmentLift n r e) hlift
  rw [exactKickH10FixedFromEnvironment_eq_lift]
  exact hfrequency k

/-- On unit inner-frequency support, the globally measurable coordinate
energy formula is exactly the smooth-core coordinate `H^10` norm. -/
theorem initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm_eq_exactKickPointScoreH10CoordinateIntegratedEnergyFormula
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (i : Fin r) (j : ℕ)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k,
      |(exactKickH10FixedFromEnvironment e).innerFrequency k| ≤ 1) :
    initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
        e target a (exactKickH10FixedFromEnvironment e) i j htarget hn hfrequency =
      exactKickPointScoreH10CoordinateIntegratedEnergyFormula e target a i j := by
  have hnormSq :
      initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
          e target a (exactKickH10FixedFromEnvironment e) i j htarget hn hfrequency ^ 2 =
        ∑ q : Fin 11,
          ∫ x, (initialHiddenKickPointScoreIteratedDerivative e target a
            (exactKickH10FixedFromEnvironment e) i (j + q.1) x) ^ 2
            ∂normalizedIntervalMeasure := by
    unfold initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
    rw [normalizedIntervalH10Norm_sq]
    apply Finset.sum_congr rfl
    intro q hq
    rw [norm_normalizedIntervalIteratedDerivL2_sq_eq_integral]
    rw [exactKickH10IteratedDeriv_shift j q.1]
    rw [iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
      e target a (exactKickH10FixedFromEnvironment e) i htarget hn hfrequency
      (j + q.1)]
  unfold exactKickPointScoreH10CoordinateIntegratedEnergyFormula
  rw [← hnormSq]
  have hnonneg :
      0 ≤ initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
        e target a (exactKickH10FixedFromEnvironment e) i j htarget hn hfrequency := by
    unfold initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
      normalizedIntervalH10Norm
    positivity
  exact (Real.sqrt_sq hnonneg).symm

/-- On the full-probability unit-frequency environment event, the H10 row
energy used in the exact-kick chord argument is jointly measurable with the
physical output-amplitude vector. -/
theorem measurable_initialHiddenKickPointScoreH10RowEnergy_on_unitFrequency
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Continuous target) (hn : 0 < n) :
    Measurable (fun p :
      {e : NonAmplitudeEnvironment n r //
        e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r} × (Fin n → ℝ) ↦
      initialHiddenKickPointScoreH10RowEnergy p.1.1 target p.2
        (exactKickH10FixedFromEnvironment p.1.1) htarget hn (by
          intro k
          exact exactKickH10FixedFrequency_abs_le_one_of_event p.1.1 p.1.2 k)) := by
  let formula : NonAmplitudeEnvironment n r × (Fin n → ℝ) → ℝ :=
    fun ea ↦ exactKickPointScoreH10IntegratedEnergyFormula ea.1 target ea.2
  have hformula : Measurable formula := by
    simpa only [formula] using
      measurable_exactKickPointScoreH10IntegratedEnergyFormula target htarget
  have hcoemeas : Measurable
      (fun p : {e : NonAmplitudeEnvironment n r //
        e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r} × (Fin n → ℝ) ↦
        (p.1.1, p.2)) := by
    exact (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hEq : (fun p :
      {e : NonAmplitudeEnvironment n r //
        e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r} × (Fin n → ℝ) ↦
      initialHiddenKickPointScoreH10RowEnergy p.1.1 target p.2
        (exactKickH10FixedFromEnvironment p.1.1) htarget hn (by
          intro k
          exact exactKickH10FixedFrequency_abs_le_one_of_event p.1.1 p.1.2 k)) =
      fun p ↦ formula (p.1.1, p.2) := by
    funext p
    have hfrequency : ∀ k,
        |(exactKickH10FixedFromEnvironment p.1.1).innerFrequency k| ≤ 1 := by
      intro k
      exact exactKickH10FixedFrequency_abs_le_one_of_event p.1.1 p.1.2 k
    have hsq := initialHiddenKickPointScoreH10RowEnergy_sq_eq_integratedEnergy
      p.1.1 target p.2 htarget hn hfrequency
    dsimp only [formula]
    unfold exactKickPointScoreH10IntegratedEnergyFormula
    calc
      initialHiddenKickPointScoreH10RowEnergy p.1.1 target p.2
          (exactKickH10FixedFromEnvironment p.1.1) htarget hn hfrequency =
        Real.sqrt
          (initialHiddenKickPointScoreH10RowEnergy p.1.1 target p.2
            (exactKickH10FixedFromEnvironment p.1.1) htarget hn hfrequency ^ 2) := by
              symm
              exact Real.sqrt_sq (Real.sqrt_nonneg _)
      _ = Real.sqrt
          (∑ i : Fin r, ∑ m : Fin 11,
            ∫ x, (initialHiddenKickPointScoreIteratedDerivative p.1.1 target p.2
              (exactKickH10FixedFromEnvironment p.1.1) i m.1 x) ^ 2
              ∂normalizedIntervalMeasure) := by rw [hsq]
      _ = exactKickPointScoreH10IntegratedEnergyFormula p.1.1 target p.2 := rfl
  rw [hEq]
  exact hformula.comp hcoemeas

end

end MMNNTrain
