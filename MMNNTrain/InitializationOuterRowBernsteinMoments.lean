import MMNNTrain.InitializationOuterWeightProjectedEnergyChiSquare
import Mathlib.Tactic

/-!
# Exact Laplace transform for one initialized outer row

This module exposes the reusable row-energy Laplace transform in a separate
public module.  Its proof uses the already established scalar Gaussian laws
and independence of the initialized coordinates; it does not reprove those
laws.

The exact next moment lemma is, for `p : ℕ`,
`E[S^p] = (1 / (3r))^p * ∏ j ∈ range p, (r + 2j)`, where
`S = ∑ i, W_i^2`.  It follows by differentiating the Laplace transform at
zero.  For `r ≥ 1`, each factor satisfies `1 + 2j/r ≤ 2(j+1)`, yielding the
paper's `E[S^p] ≤ (2/3)^p p!`.  That differentiation and moment bound are
intentionally left as the next formalization step here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem initializationOuterRowCoordinates_iIndepFun
    (n r : ℕ) (k : Fin n) :
    iIndepFun (fun i z => z (.outerWeight k i : InitializationCoordinate n r))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_iIndepFun n r).precomp
    (g := fun i : Fin r => InitializationCoordinate.outerWeight k i)
    (by intro i j h; cases h; rfl)

/-- Exact chi-square Laplace transform of the squared radius of one initialized
outer-weight row.  This is the public row-energy transform needed to extract
all radial moments by differentiation. -/
theorem initializationOuterWeightRowEnergy_integral_exp_div_two
    (n r : ℕ) (k : Fin n) (c : ℝ)
    (hcv : c * (outerWeightVariance r : ℝ) < 1) :
    ∫ z, Real.exp (c * (∑ i : Fin r,
      z (.outerWeight k i : InitializationCoordinate n r) ^ 2) / 2)
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ ^ r := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => z (.outerWeight k i)
  let Q : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => c * (X i z) ^ 2 / 2
  have hX : iIndepFun X μ := initializationOuterRowCoordinates_iIndepFun n r k
  have hQ : iIndepFun Q μ :=
    hX.comp (fun _ x => c * x ^ 2 / 2) (fun _ => by fun_prop)
  have hY : iIndepFun (fun i z => Real.exp (Q i z)) μ :=
    hQ.comp (fun _ x => Real.exp x) (fun _ => by fun_prop)
  have hYmeas (i : Fin r) : AEStronglyMeasurable
      (fun z => Real.exp (Q i z)) μ := by fun_prop
  have hcoordinate (i : Fin r) :
      ∫ z, Real.exp (Q i z) ∂μ =
        (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ := by
    have hlaw := initialization_outerWeight_hasLaw n r k i
    have htransform : AEStronglyMeasurable
        (fun x : ℝ => Real.exp (c * x ^ 2 / 2))
        (gaussianReal 0 (outerWeightVariance r)) := by fun_prop
    calc
      ∫ z, Real.exp (Q i z) ∂μ =
          ∫ x, Real.exp (c * x ^ 2 / 2)
            ∂gaussianReal 0 (outerWeightVariance r) := by
        simpa only [X, Q, μ, Function.comp_apply] using hlaw.integral_comp htransform
      _ = (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ :=
        integral_exp_signed_mul_sq_div_two_gaussianReal_zero
          c (outerWeightVariance r) hcv
  have hsum (z : InitializationCoordinate n r → ℝ) :
      ∑ i, Q i z = c * (∑ i : Fin r, z (.outerWeight k i) ^ 2) / 2 := by
    dsimp only [Q, X]
    rw [← Finset.sum_div, ← Finset.mul_sum]
  calc
    ∫ z, Real.exp (c * (∑ i : Fin r,
        z (.outerWeight k i : InitializationCoordinate n r) ^ 2) / 2) ∂μ =
        ∫ z, ∏ i, Real.exp (Q i z) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [← Real.exp_sum, hsum]
    _ = ∏ i, ∫ z, Real.exp (Q i z) ∂μ :=
      hY.integral_fun_prod_eq_prod_integral hYmeas
    _ = (Real.sqrt (1 - c * (outerWeightVariance r : ℝ)))⁻¹ ^ r := by
      simp_rw [hcoordinate]
      simp

/-- Integrability on the full chi-square Laplace-transform domain. -/
theorem initializationOuterWeightRowEnergy_integrable_exp_div_two
    (n r : ℕ) (k : Fin n) (c : ℝ)
    (hcv : c * (outerWeightVariance r : ℝ) < 1) :
    Integrable (fun z => Real.exp (c * (∑ i : Fin r,
      z (.outerWeight k i : InitializationCoordinate n r) ^ 2) / 2))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => z (.outerWeight k i)
  let Q : Fin r → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z => c * (X i z) ^ 2 / 2
  have hX : iIndepFun X μ := initializationOuterRowCoordinates_iIndepFun n r k
  have hQ : iIndepFun Q μ :=
    hX.comp (fun _ x => c * x ^ 2 / 2) (fun _ => by fun_prop)
  have hQmeas (i : Fin r) : Measurable (Q i) := by
    dsimp [Q, X]
    fun_prop
  have hcoordinate (i : Fin r) : Integrable (fun z => Real.exp (Q i z)) μ := by
    have hlaw := initialization_outerWeight_hasLaw n r k i
    have hGaussian := integrable_exp_signed_mul_sq_div_two_gaussianReal_zero
      c (outerWeightVariance r) hcv
    rw [← hlaw.map_eq] at hGaussian
    have hcoordinate :=
      (integrable_map_measure hGaussian.aestronglyMeasurable hlaw.aemeasurable).mp hGaussian
    change Integrable (fun z => Real.exp (c * z (.outerWeight k i) ^ 2 / 2)) μ
      at hcoordinate
    exact hcoordinate
  have hproduct := hQ.integrable_exp_mul_sum hQmeas (s := Finset.univ) (t := 1)
    (fun i _ => by simpa using hcoordinate i)
  have hproduct' : Integrable (fun z => Real.exp (∑ i, Q i z)) μ := by
    simpa only [one_mul, Finset.sum_apply] using hproduct
  apply hproduct'.congr
  filter_upwards with z
  dsimp only [Q, X]
  congr 1
  rw [← Finset.sum_div, ← Finset.mul_sum]

end

end MMNNTrain
