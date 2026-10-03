import MMNNTrain.Initialization.Fields.Score.InitializationExactScoreFiveProjectionQuadraticSmallBall

/-!
# A spectral-mass choice for the exact-score quadratic Chernoff parameter

The half-domain constraint can be paid directly from a bound on the sum of
signed squared eigenvalues. The resulting exponent shows the required
ratio between the remainder radius and the square root of spectral mass.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Real

noncomputable section

/-- A squared-eigenvalue budget gives the Chernoff half-domain condition at
the maximal parameter allowed by the budget. -/
theorem signedQuadratic_halfDomain_of_eigenvalue_sq_le
    {S x : ℝ} (hS : 0 < S) (hx : x ^ 2 ≤ S) :
    (3 / (2 * Real.sqrt S)) * |x| / 3 ≤ 1 / 2 := by
  have hsqrt : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  have hsq : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS.le
  have hbound : |x| ≤ Real.sqrt S := by
    nlinarith [sq_abs x, abs_nonneg x]
  calc
    (3 / (2 * Real.sqrt S)) * |x| / 3 = |x| / (2 * Real.sqrt S) := by ring
    _ ≤ Real.sqrt S / (2 * Real.sqrt S) :=
      div_le_div_of_nonneg_right hbound (by positivity)
    _ = 1 / 2 := by field_simp

/-- A finite spectral-mass bound supplies the half-domain condition for
every signed eigenvalue, without separate coordinate estimates. -/
theorem signedQuadratic_halfDomain_of_eigenvalue_sq_sum_le
    {ι : Type*} [Fintype ι] (eig : ι → ℝ) {S : ℝ}
    (hS : 0 < S) (hmass : ∑ i, eig i ^ 2 ≤ S) (i : ι) :
    (3 / (2 * Real.sqrt S)) * |eig i| / 3 ≤ 1 / 2 := by
  have hi : eig i ^ 2 ≤ ∑ j, eig j ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (eig j)) (Finset.mem_univ i)
  exact signedQuadratic_halfDomain_of_eigenvalue_sq_le hS (hi.trans hmass)

/-- Both signs of every exact-score projected Hermitian matrix satisfy the
Chernoff half-domain condition under the same positive spectral budget. -/
theorem exactScoreFiveProjection_halfDomains_of_spectralMass
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ) {S : ℝ} (hS : 0 < S)
    (hpositiveMass : ∀ j,
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
        (exactScoreProjectedHermitianMatrix e v (w j))
        (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)) k ^ 2 ≤ S)
    (hnegativeMass : ∀ j,
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
        (-exactScoreProjectedHermitianMatrix e v (w j))
        (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)).neg k ^ 2 ≤ S) :
    (∀ j k, (3 / (2 * Real.sqrt S)) *
      |sourceInitialHiddenSignedQuadraticEigenvalue
        (exactScoreProjectedHermitianMatrix e v (w j))
        (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)) k| / 3 ≤ 1 / 2) ∧
    (∀ j k, (3 / (2 * Real.sqrt S)) *
      |sourceInitialHiddenSignedQuadraticEigenvalue
        (-exactScoreProjectedHermitianMatrix e v (w j))
        (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)).neg k| / 3 ≤
          1 / 2) := by
  constructor
  · intro j k
    exact signedQuadratic_halfDomain_of_eigenvalue_sq_sum_le _ hS (hpositiveMass j) k
  · intro j k
    exact signedQuadratic_halfDomain_of_eigenvalue_sq_sum_le _ hS (hnegativeMass j) k

/-- At the same parameter, the two-sided quadratic Chernoff exponent is
exactly a negative radius-over-standard-deviation term plus `1/4`. -/
theorem signedQuadratic_chernoffExponent_at_spectralParameter
    {S d : ℝ} (hS : 0 < S) :
    -(3 / (2 * Real.sqrt S) * (d / Real.sqrt 5) / 2) +
        ((3 / (2 * Real.sqrt S)) ^ 2 / 9) * S =
      1 / 4 - 3 * d / (4 * Real.sqrt 5 * Real.sqrt S) := by
  have hsqrt : Real.sqrt S ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hS)
  have hfive : Real.sqrt (5 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hsq : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS.le
  have hratio : S / (4 * (Real.sqrt S) ^ 2) = 1 / 4 := by
    apply (div_eq_iff (by positivity : 4 * (Real.sqrt S) ^ 2 ≠ 0)).2
    nlinarith [hsq]
  calc
    -(3 / (2 * Real.sqrt S) * (d / Real.sqrt 5) / 2) +
        ((3 / (2 * Real.sqrt S)) ^ 2 / 9) * S =
      -3 * d / (4 * Real.sqrt 5 * Real.sqrt S) +
        S / (4 * (Real.sqrt S) ^ 2) := by ring
    _ = 1 / 4 - 3 * d / (4 * Real.sqrt 5 * Real.sqrt S) := by
      rw [hratio]
      ring

/-- The exact five-score small-ball estimate with its Chernoff parameter and
both half-domain premises discharged by one positive spectral-mass budget. -/
theorem measure_exactScoreFiveProjectionVector_norm_le_of_spectralMass
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (w : Fin 5 → Fin r → ℝ)
    {sigma radius remainderRadius S : ℝ}
    (htarget : Continuous target) (hv : Continuous v)
    (hsigma : 0 < sigma)
    (hsingular : sigma ≤
      LinearMap.singularValues
        ((Real.sqrt (1 / 3 : ℝ) • exactScoreFiveProjectionLinearMap e target v w).toLinearMap)
          4)
    (hremainder : 0 ≤ remainderRadius) (hS : 0 < S)
    (hpositiveMass : ∀ j,
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
        (exactScoreProjectedHermitianMatrix e v (w j))
        (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)) k ^ 2 ≤ S)
    (hnegativeMass : ∀ j,
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
        (-exactScoreProjectedHermitianMatrix e v (w j))
        (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)).neg k ^ 2 ≤ S) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖exactScoreFiveProjectionVector e target v w z‖ ≤ radius} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (radius + remainderRadius))) ^ 5 +
      5 * ENNReal.ofReal
        (2 * Real.exp (1 / 4 - 3 * remainderRadius /
          (4 * Real.sqrt 5 * Real.sqrt S))) := by
  have hhalf := exactScoreFiveProjection_halfDomains_of_spectralMass
    e v w hS hpositiveMass hnegativeMass
  have htau : 0 ≤ 3 / (2 * Real.sqrt S) := by positivity
  have hraw := measure_exactScoreFiveProjectionVector_norm_le_of_quadratic_spectral_budget
    (sigma := sigma) (radius := radius) (remainderRadius := remainderRadius)
    (tau := 3 / (2 * Real.sqrt S)) (spectralMass := S)
    hn e target v w htarget hv hsigma hsingular hremainder htau
      hpositiveMass hnegativeMass hhalf.1 hhalf.2
  simpa only [signedQuadratic_chernoffExponent_at_spectralParameter hS] using hraw

#print axioms signedQuadratic_halfDomain_of_eigenvalue_sq_le
#print axioms exactScoreFiveProjection_halfDomains_of_spectralMass
#print axioms signedQuadratic_chernoffExponent_at_spectralParameter
#print axioms measure_exactScoreFiveProjectionVector_norm_le_of_spectralMass

end

end MMNNTrain
