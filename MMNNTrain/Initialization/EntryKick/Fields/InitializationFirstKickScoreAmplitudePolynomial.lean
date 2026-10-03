import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreEnergy
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenResponseL2Fields
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
The exact degree-two dependence of a first hidden-kick score on the initial
output-amplitude vector.  This is a deterministic polynomial identity, not a
conditional Gaussian or small-ball statement.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The coefficient of one amplitude coordinate in the offset--response part
of an exact initial hidden-kick score. -/
def initialHiddenKickScoreLinearCoefficient {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (i : Fin r) (l : Fin n) : ℝ :=
  ∫ y, initialResidualOffset e target y * initialHiddenResponseFeature e l i y * v y
    ∂normalizedIntervalMeasure

/-- The coefficient of an ordered pair of amplitude coordinates in the
output-field--response part of an exact initial hidden-kick score. -/
def initialHiddenKickScoreQuadraticCoefficient {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (i : Fin r) (k l : Fin n) : ℝ :=
  ∫ y, initialOuterFeatureFromEnvironment e k y * initialHiddenResponseFeature e l i y * v y
    ∂normalizedIntervalMeasure

/-- Under the displayed coefficient integrability assumptions, the exact
kick score has no constant term and is a finite linear-plus-quadratic
polynomial in the physical initialized amplitudes. -/
theorem initialHiddenKickScore_eq_amplitude_linear_add_quadratic
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (v : ℝ → ℝ) (i : Fin r)
    (hlinear : ∀ l : Fin n, Integrable (fun y ↦
      initialResidualOffset e target y * initialHiddenResponseFeature e l i y * v y)
      normalizedIntervalMeasure)
    (hquadratic : ∀ k l : Fin n, Integrable (fun y ↦
      initialOuterFeatureFromEnvironment e k y * initialHiddenResponseFeature e l i y * v y)
      normalizedIntervalMeasure) :
    initialHiddenKickScore e target a v i =
      (∑ l, a l * initialHiddenKickScoreLinearCoefficient e target v i l) +
        ∑ k, ∑ l, a k * a l * initialHiddenKickScoreQuadraticCoefficient e v i k l := by
  have hpointwise :
      (fun y ↦
        (initialResidualOffset e target y + initialOutputAmplitudeLinearMap e y a) *
          initialHiddenResponseLinearMap e i y a * v y) =
      fun y ↦ (∑ l, a l *
          (initialResidualOffset e target y * initialHiddenResponseFeature e l i y * v y)) +
        ∑ k, ∑ l, a k * a l *
          (initialOuterFeatureFromEnvironment e k y * initialHiddenResponseFeature e l i y * v y) := by
    funext y
    dsimp [initialOutputAmplitudeLinearMap, initialHiddenResponseLinearMap,
      initialHiddenResponseFeature]
    simp_rw [add_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro l _
      ring
    · apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
  rw [initialHiddenKickScore, hpointwise]
  have hlinear_scaled (l : Fin n) : Integrable (fun y ↦ a l *
      (initialResidualOffset e target y * initialHiddenResponseFeature e l i y * v y))
      normalizedIntervalMeasure :=
    (hlinear l).const_mul (a l)
  have hquadratic_scaled (k l : Fin n) : Integrable (fun y ↦ a k * a l *
      (initialOuterFeatureFromEnvironment e k y * initialHiddenResponseFeature e l i y * v y))
      normalizedIntervalMeasure :=
    (hquadratic k l).const_mul (a k * a l)
  have hlinear_sum : Integrable (fun y ↦ ∑ l, a l *
      (initialResidualOffset e target y * initialHiddenResponseFeature e l i y * v y))
      normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ fun l _ ↦ hlinear_scaled l
  have hquadratic_inner (k : Fin n) : Integrable (fun y ↦ ∑ l, a k * a l *
      (initialOuterFeatureFromEnvironment e k y * initialHiddenResponseFeature e l i y * v y))
      normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ fun l _ ↦ hquadratic_scaled k l
  have hquadratic_sum : Integrable (fun y ↦ ∑ k, ∑ l, a k * a l *
      (initialOuterFeatureFromEnvironment e k y * initialHiddenResponseFeature e l i y * v y))
      normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ fun k _ ↦ hquadratic_inner k
  have hquadratic_integral (k : Fin n) :
      (∫ y, ∑ l, a k * a l *
        (initialOuterFeatureFromEnvironment e k y * initialHiddenResponseFeature e l i y * v y)
          ∂normalizedIntervalMeasure) =
        ∑ l, ∫ y, a k * a l *
          (initialOuterFeatureFromEnvironment e k y * initialHiddenResponseFeature e l i y * v y)
          ∂normalizedIntervalMeasure := by
    rw [integral_finsetSum Finset.univ fun l _ ↦ hquadratic_scaled k l]
  rw [integral_add hlinear_sum hquadratic_sum,
    integral_finsetSum Finset.univ fun l _ ↦ hlinear_scaled l,
    integral_finsetSum Finset.univ fun k _ ↦ hquadratic_inner k]
  simp_rw [hquadratic_integral]
  simp_rw [integral_const_mul]
  simp only [initialHiddenKickScoreLinearCoefficient,
    initialHiddenKickScoreQuadraticCoefficient]

end

end MMNNTrain
