import MMNNTrain.Model.Operators.InnerKernelCompactifiedChordMesh

/-!
Quantitative endpoint regularity for the compactified inner-kernel chord.

The removable-singularity integral representation turns separate endpoint
motions into averages of the one-Lipschitz derivative section.  The estimates
here give the full two-endpoint modulus needed by a finite chart mesh.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem continuous_innerKernelLeftDerivative_comp_segment {n r : ℕ}
    (fixed : FixedParameters n r) (x y z : ℝ) :
    Continuous (fun t : ℝ ↦ innerKernelLeftDerivative fixed (y + t * (x - y)) z) := by
  unfold innerKernelLeftDerivative
  apply continuous_const.mul
  apply continuous_finsetSum Finset.univ
  intro j _
  have hphase : Continuous (fun t : ℝ ↦
      fixed.innerFrequency j * (y + t * (x - y)) + fixed.innerPhase j) :=
    (continuous_const.mul
      (continuous_const.add (continuous_id.mul continuous_const))).add continuous_const
  exact (continuous_const.mul (Real.continuous_cos.comp hphase)).mul continuous_const

/-- Under the unit-frequency event, the compactified chord is one-Lipschitz
in its left endpoint, uniformly in the other endpoint and integration variable. -/
theorem abs_innerKernelCompactifiedChord_sub_firstEndpoint_le_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (x x' y z : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |innerKernelCompactifiedChord fixed x y z - innerKernelCompactifiedChord fixed x' y z| ≤
      |x - x'| := by
  have hcontinuous (u : ℝ) :
      Continuous (fun t : ℝ ↦ innerKernelLeftDerivative fixed (y + t * (u - y)) z) :=
    continuous_innerKernelLeftDerivative_comp_segment fixed u y z
  have hintegrable (u : ℝ) :
      IntervalIntegrable
        (fun t : ℝ ↦ innerKernelLeftDerivative fixed (y + t * (u - y)) z) volume 0 1 :=
    (hcontinuous u).intervalIntegrable 0 1
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖innerKernelLeftDerivative fixed (y + t * (x - y)) z -
          innerKernelLeftDerivative fixed (y + t * (x' - y)) z‖ ≤ |x - x'| := by
    intro t ht
    have ht0 : 0 < t := by simpa using ht.1
    have ht1 : t ≤ 1 := by simpa using ht.2
    rw [Real.norm_eq_abs]
    calc
      |innerKernelLeftDerivative fixed (y + t * (x - y)) z -
          innerKernelLeftDerivative fixed (y + t * (x' - y)) z| ≤
          |(y + t * (x - y)) - (y + t * (x' - y))| :=
        abs_innerKernelLeftDerivative_sub_le_of_abs_innerFrequency_le_one fixed hn _ _ z
          hfrequency
      _ = |t| * |x - x'| := by
        rw [show (y + t * (x - y)) - (y + t * (x' - y)) = t * (x - x') by ring, abs_mul]
      _ ≤ 1 * |x - x'| := by
        gcongr
        exact (abs_le.2 ⟨by linarith, ht1⟩).trans (by norm_num)
      _ = |x - x'| := one_mul _
  calc
    |innerKernelCompactifiedChord fixed x y z - innerKernelCompactifiedChord fixed x' y z| =
        |(∫ t in (0 : ℝ)..1, innerKernelLeftDerivative fixed (y + t * (x - y)) z) -
          ∫ t in (0 : ℝ)..1, innerKernelLeftDerivative fixed (y + t * (x' - y)) z| := by
      rw [innerKernelCompactifiedChord_eq_integral, innerKernelCompactifiedChord_eq_integral]
    _ = |∫ t in (0 : ℝ)..1,
          (innerKernelLeftDerivative fixed (y + t * (x - y)) z -
            innerKernelLeftDerivative fixed (y + t * (x' - y)) z)| := by
      rw [intervalIntegral.integral_sub (hintegrable x) (hintegrable x')]
    _ ≤ |x - x'| * |(1 : ℝ) - 0| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = |x - x'| := by norm_num

/-- Under the unit-frequency event, the compactified chord is one-Lipschitz
in its right endpoint, uniformly in the left endpoint and integration variable. -/
theorem abs_innerKernelCompactifiedChord_sub_secondEndpoint_le_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (x y y' z : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |innerKernelCompactifiedChord fixed x y z - innerKernelCompactifiedChord fixed x y' z| ≤
      |y - y'| := by
  have hcontinuous (u : ℝ) :
      Continuous (fun t : ℝ ↦ innerKernelLeftDerivative fixed (u + t * (x - u)) z) :=
    continuous_innerKernelLeftDerivative_comp_segment fixed x u z
  have hintegrable (u : ℝ) :
      IntervalIntegrable
        (fun t : ℝ ↦ innerKernelLeftDerivative fixed (u + t * (x - u)) z) volume 0 1 :=
    (hcontinuous u).intervalIntegrable 0 1
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖innerKernelLeftDerivative fixed (y + t * (x - y)) z -
          innerKernelLeftDerivative fixed (y' + t * (x - y')) z‖ ≤ |y - y'| := by
    intro t ht
    have ht0 : 0 < t := by simpa using ht.1
    have ht1 : t ≤ 1 := by simpa using ht.2
    rw [Real.norm_eq_abs]
    calc
      |innerKernelLeftDerivative fixed (y + t * (x - y)) z -
          innerKernelLeftDerivative fixed (y' + t * (x - y')) z| ≤
          |(y + t * (x - y)) - (y' + t * (x - y'))| :=
        abs_innerKernelLeftDerivative_sub_le_of_abs_innerFrequency_le_one fixed hn _ _ z
          hfrequency
      _ = |1 - t| * |y - y'| := by
        rw [show (y + t * (x - y)) - (y' + t * (x - y')) = (1 - t) * (y - y') by ring,
          abs_mul]
      _ ≤ 1 * |y - y'| := by
        gcongr
        rw [abs_of_nonneg (sub_nonneg.mpr ht1)]
        linarith
      _ = |y - y'| := one_mul _
  calc
    |innerKernelCompactifiedChord fixed x y z - innerKernelCompactifiedChord fixed x y' z| =
        |(∫ t in (0 : ℝ)..1, innerKernelLeftDerivative fixed (y + t * (x - y)) z) -
          ∫ t in (0 : ℝ)..1, innerKernelLeftDerivative fixed (y' + t * (x - y')) z| := by
      rw [innerKernelCompactifiedChord_eq_integral, innerKernelCompactifiedChord_eq_integral]
    _ = |∫ t in (0 : ℝ)..1,
          (innerKernelLeftDerivative fixed (y + t * (x - y)) z -
            innerKernelLeftDerivative fixed (y' + t * (x - y')) z)| := by
      rw [intervalIntegral.integral_sub (hintegrable y) (hintegrable y')]
    _ ≤ |y - y'| * |(1 : ℝ) - 0| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = |y - y'| := by norm_num

/-- The compactified chord chart has the explicit `ℓ¹` endpoint modulus used
by a finite `(x,y)` mesh. -/
theorem abs_innerKernelCompactifiedChord_sub_le_of_abs_innerFrequency_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (x y x' y' z : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |innerKernelCompactifiedChord fixed x y z - innerKernelCompactifiedChord fixed x' y' z| ≤
      |x - x'| + |y - y'| := by
  calc
    |innerKernelCompactifiedChord fixed x y z - innerKernelCompactifiedChord fixed x' y' z| ≤
        |innerKernelCompactifiedChord fixed x y z - innerKernelCompactifiedChord fixed x' y z| +
          |innerKernelCompactifiedChord fixed x' y z - innerKernelCompactifiedChord fixed x' y' z| :=
      abs_sub_le _ _ _
    _ ≤ |x - x'| + |y - y'| :=
      add_le_add
        (abs_innerKernelCompactifiedChord_sub_firstEndpoint_le_of_abs_innerFrequency_le_one fixed hn x x' y z
          hfrequency)
        (abs_innerKernelCompactifiedChord_sub_secondEndpoint_le_of_abs_innerFrequency_le_one fixed hn x' y y' z
          hfrequency)

end

end MMNNTrain
