import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianParametrixCandidate

/-!
# Hard cutoff for the population Gaussian parametrix

Only an `L²` reconstruction estimate is needed, so the parametrix may use the
measurable indicator of the closed interior interval.  This avoids spending derivative
bounds on a smooth cutoff.  The two interface points belong to the cutoff, as dictated
by `Icc`; consequently the support theorem below is exact and vanishing is stated
strictly outside the interior interval.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Indicator of the physical source interval with endpoint depth `d` removed. -/
def postKickPopulationGaussianHardCutoff (d x : ℝ) : ℝ :=
  (Icc (-1 + d) (1 - d)).indicator (fun _ ↦ (1 : ℝ)) x

/-- The hard-cutoff version of the concrete population-parametrix candidate. -/
def postKickPopulationGaussianHardCutoffCandidate
    {r : ℕ} (d scale : ℝ) (tangent : ℝ → EuclideanSpace ℝ (Fin r))
    (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  postKickPopulationGaussianHardCutoff d x *
    postKickPopulationGaussianParametrixCandidate scale tangent v x

theorem measurable_postKickPopulationGaussianHardCutoff (d : ℝ) :
    Measurable (postKickPopulationGaussianHardCutoff d) := by
  exact measurable_const.indicator measurableSet_Icc

theorem abs_postKickPopulationGaussianHardCutoff_le_one (d x : ℝ) :
    |postKickPopulationGaussianHardCutoff d x| ≤ 1 := by
  by_cases hx : x ∈ Icc (-1 + d) (1 - d) <;>
    simp [postKickPopulationGaussianHardCutoff, hx]

/-- Measurability is inherited from the uncut candidate. -/
theorem measurable_postKickPopulationGaussianHardCutoffCandidate
    {r : ℕ} (d scale : ℝ) (tangent : ℝ → EuclideanSpace ℝ (Fin r))
    (v : ℝ → ℝ)
    (hcandidate : Measurable
      (postKickPopulationGaussianParametrixCandidate scale tangent v)) :
    Measurable (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) := by
  exact (measurable_postKickPopulationGaussianHardCutoff d).mul hcandidate

/-- A global bound for the uncut candidate is preserved by the hard cutoff. -/
theorem abs_postKickPopulationGaussianHardCutoffCandidate_le
    {r : ℕ} (d scale C : ℝ) (tangent : ℝ → EuclideanSpace ℝ (Fin r))
    (v : ℝ → ℝ)
    (hcandidate : ∀ x,
      |postKickPopulationGaussianParametrixCandidate scale tangent v x| ≤ C)
    (x : ℝ) :
    |postKickPopulationGaussianHardCutoffCandidate d scale tangent v x| ≤ C := by
  unfold postKickPopulationGaussianHardCutoffCandidate
  rw [abs_mul]
  calc
    |postKickPopulationGaussianHardCutoff d x| *
        |postKickPopulationGaussianParametrixCandidate scale tangent v x| ≤
        1 * C := mul_le_mul
          (abs_postKickPopulationGaussianHardCutoff_le_one d x)
          (hcandidate x) (abs_nonneg _) (by norm_num)
    _ = C := one_mul C

@[simp] theorem postKickPopulationGaussianHardCutoff_eq_one
    {d x : ℝ} (hx : x ∈ Icc (-1 + d) (1 - d)) :
    postKickPopulationGaussianHardCutoff d x = 1 := by
  simp [postKickPopulationGaussianHardCutoff, hx]

@[simp] theorem postKickPopulationGaussianHardCutoff_eq_zero
    {d x : ℝ} (hx : x ∉ Icc (-1 + d) (1 - d)) :
    postKickPopulationGaussianHardCutoff d x = 0 := by
  simp [postKickPopulationGaussianHardCutoff, hx]

/-- Exact nonzero support of the closed hard cutoff. -/
theorem postKickPopulationGaussianHardCutoff_ne_zero_iff (d x : ℝ) :
    postKickPopulationGaussianHardCutoff d x ≠ 0 ↔
      x ∈ Icc (-1 + d) (1 - d) := by
  by_cases hx : x ∈ Icc (-1 + d) (1 - d) <;>
    simp [postKickPopulationGaussianHardCutoff, hx]

/-- The cutoff candidate has no support outside the closed interior interval. -/
theorem postKickPopulationGaussianHardCutoffCandidate_eq_zero_of_not_mem
    {r : ℕ} {d scale x : ℝ} {tangent : ℝ → EuclideanSpace ℝ (Fin r)}
    {v : ℝ → ℝ} (hx : x ∉ Icc (-1 + d) (1 - d)) :
    postKickPopulationGaussianHardCutoffCandidate d scale tangent v x = 0 := by
  simp [postKickPopulationGaussianHardCutoffCandidate,
    postKickPopulationGaussianHardCutoff_eq_zero hx]

/-- In particular, the candidate vanishes in either strict endpoint layer. -/
theorem postKickPopulationGaussianHardCutoffCandidate_eq_zero_of_endpoint
    {r : ℕ} {d scale x : ℝ} {tangent : ℝ → EuclideanSpace ℝ (Fin r)}
    {v : ℝ → ℝ} (hx : x < -1 + d ∨ 1 - d < x) :
    postKickPopulationGaussianHardCutoffCandidate d scale tangent v x = 0 := by
  apply postKickPopulationGaussianHardCutoffCandidate_eq_zero_of_not_mem
  intro hmem
  rcases hx with hx | hx <;> linarith [hmem.1, hmem.2]

/-- A point with twice the cutoff clearance remains in the cutoff throughout the
rescaled local window `|u| ≤ U`, provided `U / scale ≤ d`. -/
theorem add_div_mem_postKickPopulationGaussianHardCutoffInterior
    {x u scale U d : ℝ} (hscale : 0 < scale)
    (hx : x ∈ Icc (-1 + 2 * d) (1 - 2 * d))
    (hu : |u| ≤ U) (hwindow : U / scale ≤ d) :
    x + u / scale ∈ Icc (-1 + d) (1 - d) := by
  have hulower : -U ≤ u := (neg_le_of_abs_le hu)
  have huupper : u ≤ U := (le_of_abs_le hu)
  have hdivLower : -d ≤ u / scale := by
    have : -d ≤ -U / scale := by
      rw [neg_div]
      exact neg_le_neg hwindow
    exact this.trans ((div_le_div_iff_of_pos_right hscale).2 hulower)
  have hdivUpper : u / scale ≤ d :=
    ((div_le_div_iff_of_pos_right hscale).2 huupper).trans hwindow
  constructor <;> linarith [hx.1, hx.2]

/-- On the whole rescaled local window, the hard-cutoff candidate is literally the
uncut parametrix candidate. -/
theorem postKickPopulationGaussianHardCutoffCandidate_add_div_eq
    {r : ℕ} {d scale U x u : ℝ}
    {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    (hscale : 0 < scale)
    (hx : x ∈ Icc (-1 + 2 * d) (1 - 2 * d))
    (hu : |u| ≤ U) (hwindow : U / scale ≤ d) :
    postKickPopulationGaussianHardCutoffCandidate d scale tangent v
        (x + u / scale) =
      postKickPopulationGaussianParametrixCandidate scale tangent v
        (x + u / scale) := by
  unfold postKickPopulationGaussianHardCutoffCandidate
  rw [postKickPopulationGaussianHardCutoff_eq_one
    (add_div_mem_postKickPopulationGaussianHardCutoffInterior
      hscale hx hu hwindow), one_mul]

end

end MMNNTrain
