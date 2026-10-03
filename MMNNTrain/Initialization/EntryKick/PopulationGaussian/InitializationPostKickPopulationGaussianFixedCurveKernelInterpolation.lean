import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianFixedCurveKernelHoeffding
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Grid-to-uniform interpolation for fixed-curve covariance kernels

This is the deterministic continuum half of fixed-curve concentration.  An
outer-row `ℓ¹` bound controls the empirical kernel, while a uniform curve
envelope controls the Gaussian population kernel.  A curve net and the
compactified endpoint grid then upgrade finite discrepancy bounds to the
whole admissible curve/source class.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Complete outer rows whose weight vectors have uniformly bounded `ℓ¹` norm. -/
def postKickFixedCurveRowL1Bound {n r : ℕ}
    (rows : Fin n → ℝ × (Fin r → ℝ)) (R : ℝ) : Prop :=
  ∀ k, ∑ i, |(rows k).2 i| ≤ R

private theorem abs_weighted_curve_value_sub_le
    {r : ℕ} (w : Fin r → ℝ) (A B : Fin r → ℝ) {R D : ℝ}
    (hD : 0 ≤ D) (hw : ∑ i, |w i| ≤ R)
    (hAB : ∀ i, |A i - B i| ≤ D) :
    |∑ i, w i * A i - ∑ i, w i * B i| ≤ R * D := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, (w i * A i - w i * B i)| =
        |∑ i, w i * (A i - B i)| := by
          congr 2
          funext i
          ring
    _ ≤ ∑ i, |w i * (A i - B i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |w i| * |A i - B i| := by simp only [abs_mul]
    _ ≤ ∑ i, |w i| * D := by
      gcongr with i
      exact hAB i
    _ = (∑ i, |w i|) * D := by rw [Finset.sum_mul]
    _ ≤ R * D := mul_le_mul_of_nonneg_right hw hD

private theorem abs_postKickFixedCurveCovarianceRow_sub_le
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (x y x' y' : ℝ) (p : ℝ × (Fin r → ℝ)) {R Dx Dy : ℝ}
    (hDx : 0 ≤ Dx) (hDy : 0 ≤ Dy)
    (hw : ∑ i, |p.2 i| ≤ R)
    (hx : ∀ i, |Theta x i - Psi x' i| ≤ Dx)
    (hy : ∀ i, |Theta y i - Psi y' i| ≤ Dy) :
    |postKickFixedCurveCovarianceRow Theta x y p -
        postKickFixedCurveCovarianceRow Psi x' y' p| ≤ R * (Dx + Dy) := by
  let sx := Real.sin (p.1 + ∑ i, p.2 i * Theta x i)
  let sy := Real.sin (p.1 + ∑ i, p.2 i * Theta y i)
  let sx' := Real.sin (p.1 + ∑ i, p.2 i * Psi x' i)
  let sy' := Real.sin (p.1 + ∑ i, p.2 i * Psi y' i)
  have hsx : |sx - sx'| ≤ R * Dx := by
    calc
      |sx - sx'| ≤ |(p.1 + ∑ i, p.2 i * Theta x i) -
          (p.1 + ∑ i, p.2 i * Psi x' i)| := Real.abs_sin_sub_sin_le _ _
      _ = |∑ i, p.2 i * Theta x i - ∑ i, p.2 i * Psi x' i| := by ring_nf
      _ ≤ R * Dx := abs_weighted_curve_value_sub_le p.2 _ _ hDx hw hx
  have hsy : |sy - sy'| ≤ R * Dy := by
    calc
      |sy - sy'| ≤ |(p.1 + ∑ i, p.2 i * Theta y i) -
          (p.1 + ∑ i, p.2 i * Psi y' i)| := Real.abs_sin_sub_sin_le _ _
      _ = |∑ i, p.2 i * Theta y i - ∑ i, p.2 i * Psi y' i| := by ring_nf
      _ ≤ R * Dy := abs_weighted_curve_value_sub_le p.2 _ _ hDy hw hy
  have hR : 0 ≤ R :=
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hw
  change |sx * sy - sx' * sy'| ≤ _
  calc
    |sx * sy - sx' * sy'| = |sx * (sy - sy') + (sx - sx') * sy'| := by ring_nf
    _ ≤ |sx| * |sy - sy'| + |sx - sx'| * |sy'| := by
      simpa only [abs_mul] using abs_add_le (sx * (sy - sy')) ((sx - sx') * sy')
    _ ≤ 1 * (R * Dy) + (R * Dx) * 1 := by
      apply add_le_add
      · exact mul_le_mul (Real.abs_sin_le_one _) hsy
          (abs_nonneg _) (by positivity)
      · exact mul_le_mul hsx (Real.abs_sin_le_one _)
          (abs_nonneg _) (mul_nonneg hR hDx)
    _ = R * (Dx + Dy) := by ring

/-- On the row `ℓ¹` event, the empirical fixed-curve kernel is Lipschitz in
the two curve values. -/
theorem abs_postKickFixedCurveEmpiricalCovarianceKernel_sub_le
    {n r : ℕ} (hn : n ≠ 0)
    (Theta Psi : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) {R Dx Dy : ℝ}
    (hrows : postKickFixedCurveRowL1Bound rows R)
    (hDx : 0 ≤ Dx) (hDy : 0 ≤ Dy)
    {x y x' y' : ℝ}
    (hx : ∀ i, |Theta x i - Psi x' i| ≤ Dx)
    (hy : ∀ i, |Theta y i - Psi y' i| ≤ Dy) :
    |postKickFixedCurveEmpiricalCovarianceKernel Theta rows x y -
        postKickFixedCurveEmpiricalCovarianceKernel Psi rows x' y'| ≤
      R * (Dx + Dy) := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  unfold postKickFixedCurveEmpiricalCovarianceKernel
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr hnpos)]
  calc
    (n : ℝ)⁻¹ *
        |∑ k, (postKickFixedCurveCovarianceRow Theta x y (rows k) -
          postKickFixedCurveCovarianceRow Psi x' y' (rows k))| ≤
      (n : ℝ)⁻¹ * ∑ k,
        |postKickFixedCurveCovarianceRow Theta x y (rows k) -
          postKickFixedCurveCovarianceRow Psi x' y' (rows k)| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, R * (Dx + Dy) := by
      gcongr with k
      exact abs_postKickFixedCurveCovarianceRow_sub_le
        Theta Psi x y x' y' (rows k) hDx hDy (hrows k) hx hy
    _ = R * (Dx + Dy) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

private theorem abs_gaussian_damping_sub_le {a u v : ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-(a * u / 2)) / 2 - Real.exp (-(a * v / 2)) / 2| ≤
      (a / 4) * |u - v| := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-(a * t / 2)) / 2
  have hderiv (t : ℝ) :
      HasDerivAt f (Real.exp (-(a * t / 2)) * (-(a / 2)) / 2) t := by
    have hlinear : HasDerivAt (fun s : ℝ ↦ a * s / 2) (a / 2) t :=
      (hasDerivAt_const_mul a).div_const 2
    simpa only [f, Pi.neg_apply] using hlinear.neg.exp.div_const 2
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (max u v)) :
      ‖deriv f t‖ ≤ a / 4 := by
    rw [hderiv t |>.deriv, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_div, abs_of_nonneg ha, abs_of_nonneg (Real.exp_pos _).le]
    norm_num
    have hexp : Real.exp (-(a * t / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [ht.1]
    calc
      Real.exp (-(a * t / 2)) * (a / 2) / 2 =
          (a / 4) * Real.exp (-(a * t / 2)) := by ring
      _ ≤ (a / 4) * 1 := by gcongr
      _ = a / 4 := by ring
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := f) (s := Icc (0 : ℝ) (max u v))
    (fun t _ ↦ (hderiv t).differentiableAt) hbound (convex_Icc _ _)
    ⟨hu, le_max_left _ _⟩ ⟨hv, le_max_right _ _⟩
  calc
    |Real.exp (-(a * u / 2)) / 2 - Real.exp (-(a * v / 2)) / 2| =
        ‖f v - f u‖ := by simp only [f, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ (a / 4) * ‖v - u‖ := hmean
    _ = (a / 4) * |u - v| := by rw [Real.norm_eq_abs, abs_sub_comm]

private theorem abs_postKickHiddenCurveChordSq_sub_le
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ) {H Dx Dy : ℝ}
    (hH : 0 ≤ H)
    {x y x' y' : ℝ}
    (hThetaX : ∀ i, |Theta x i| ≤ H) (hThetaY : ∀ i, |Theta y i| ≤ H)
    (hPsiX : ∀ i, |Psi x' i| ≤ H) (hPsiY : ∀ i, |Psi y' i| ≤ H)
    (hx : ∀ i, |Theta x i - Psi x' i| ≤ Dx)
    (hy : ∀ i, |Theta y i - Psi y' i| ≤ Dy) :
    |postKickHiddenCurveChordSq r Theta x y -
        postKickHiddenCurveChordSq r Psi x' y'| ≤
      (r : ℝ) * (4 * H * (Dx + Dy)) := by
  unfold postKickHiddenCurveChordSq
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, ((Theta x i - Theta y i) ^ 2 -
        (Psi x' i - Psi y' i) ^ 2)| ≤
      ∑ i, |(Theta x i - Theta y i) ^ 2 -
        (Psi x' i - Psi y' i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin r, 4 * H * (Dx + Dy) := by
      gcongr with i
      rw [sq_sub_sq, abs_mul]
      have hdiff :
          |(Theta x i - Theta y i) - (Psi x' i - Psi y' i)| ≤ Dx + Dy := by
        calc
          |(Theta x i - Theta y i) - (Psi x' i - Psi y' i)| =
              |(Theta x i - Psi x' i) + -(Theta y i - Psi y' i)| := by ring_nf
          _ ≤ |Theta x i - Psi x' i| + |-(Theta y i - Psi y' i)| :=
            abs_add_le _ _
          _ = |Theta x i - Psi x' i| + |Theta y i - Psi y' i| := by
            rw [abs_neg]
          _ ≤ Dx + Dy := add_le_add (hx i) (hy i)
      have hsum :
          |(Theta x i - Theta y i) + (Psi x' i - Psi y' i)| ≤ 4 * H := by
        calc
          |(Theta x i - Theta y i) + (Psi x' i - Psi y' i)| ≤
              |Theta x i| + |Theta y i| + |Psi x' i| + |Psi y' i| := by
                calc
                  _ ≤ |Theta x i - Theta y i| + |Psi x' i - Psi y' i| :=
                    abs_add_le _ _
                  _ ≤ (|Theta x i| + |Theta y i|) +
                      (|Psi x' i| + |Psi y' i|) :=
                    add_le_add (abs_sub _ _) (abs_sub _ _)
                  _ = _ := by ring
          _ ≤ 4 * H := by
            linarith [hThetaX i, hThetaY i, hPsiX i, hPsiY i]
      apply mul_le_mul
      · exact hsum
      · exact hdiff
      · exact abs_nonneg _
      · exact mul_nonneg (by positivity) hH
    _ = (r : ℝ) * (4 * H * (Dx + Dy)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Uniformly bounded curves give an explicit population-kernel modulus. -/
theorem abs_postKickPopulationGaussianCovarianceKernel_sub_le
    {r : ℕ} (hr : r ≠ 0) (Theta Psi : ℝ → Fin r → ℝ)
    {H Dx Dy : ℝ} (hH : 0 ≤ H) (hDx : 0 ≤ Dx) (hDy : 0 ≤ Dy)
    {x y x' y' : ℝ}
    (hThetaX : ∀ i, |Theta x i| ≤ H) (hThetaY : ∀ i, |Theta y i| ≤ H)
    (hPsiX : ∀ i, |Psi x' i| ≤ H) (hPsiY : ∀ i, |Psi y' i| ≤ H)
    (hx : ∀ i, |Theta x i - Psi x' i| ≤ Dx)
    (hy : ∀ i, |Theta y i - Psi y' i| ≤ Dy) :
    |postKickPopulationGaussianCovarianceKernel r Theta x y -
        postKickPopulationGaussianCovarianceKernel r Psi x' y'| ≤
      (H / 3) * (Dx + Dy) := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  let a : ℝ := 1 / (3 * (r : ℝ))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hraw := abs_gaussian_damping_sub_le ha
    (postKickHiddenCurveChordSq_nonneg r Theta x y)
    (postKickHiddenCurveChordSq_nonneg r Psi x' y')
  have hchord := abs_postKickHiddenCurveChordSq_sub_le Theta Psi
    hH hThetaX hThetaY hPsiX hPsiY hx hy
  unfold postKickPopulationGaussianCovarianceKernel at ⊢
  have hid (S : ℝ) : -(S / (6 * (r : ℝ))) = -(a * S / 2) := by
    dsimp only [a]
    field_simp
    ring
  rw [hid, hid]
  calc
    |Real.exp (-(a * postKickHiddenCurveChordSq r Theta x y / 2)) / 2 -
        Real.exp (-(a * postKickHiddenCurveChordSq r Psi x' y' / 2)) / 2| ≤
      (a / 4) * |postKickHiddenCurveChordSq r Theta x y -
        postKickHiddenCurveChordSq r Psi x' y'| := hraw
    _ ≤ (a / 4) * ((r : ℝ) * (4 * H * (Dx + Dy))) := by gcongr
    _ = (H / 3) * (Dx + Dy) := by
      dsimp only [a]
      field_simp

/-- Curve-net and endpoint-grid control upgrades to a uniform covariance
kernel discrepancy over the whole admissible curve class. -/
theorem abs_postKickFixedCurveCovarianceKernelDeviation_le_of_curveNet_grid
    {n r N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {I : Type*} [Fintype I] (ThetaNet : I → ℝ → Fin r → ℝ)
    (admissible : Set (ℝ → Fin r → ℝ))
    (rows : Fin n → ℝ × (Fin r → ℝ))
    {R H L delta epsilon : ℝ}
    (hrows : postKickFixedCurveRowL1Bound rows R)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hdelta : 0 ≤ delta)
    (hbound : ∀ Theta ∈ admissible, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j| ≤ H)
    (hnetBound : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |ThetaNet i t j| ≤ H)
    (hnetLip : ∀ i, ∀ s t, ∀ j,
      |ThetaNet i s j - ThetaNet i t j| ≤ L * |s - t|)
    (hcover : ∀ Theta ∈ admissible, ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j - ThetaNet i t j| ≤ delta)
    (hgrid : ∀ i, ∀ q ∈ compactifiedChordEndpointGrid N,
      |postKickFixedCurveCovarianceKernelDeviation
        (ThetaNet i) rows q.1 q.2| ≤ epsilon)
    {Theta : ℝ → Fin r → ℝ} (hTheta : Theta ∈ admissible)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |postKickFixedCurveCovarianceKernelDeviation Theta rows x y| ≤
      epsilon + (R + H / 3) * (2 * delta + L * (4 / N)) := by
  obtain ⟨i, hi⟩ := hcover Theta hTheta
  obtain ⟨q, hq, hqx, hqy, hqdist⟩ :=
    compactifiedChordEndpointGrid_covers hN x hx y hy
  let Dx := delta + L * |x - q.1|
  let Dy := delta + L * |y - q.2|
  have hDx : 0 ≤ Dx := add_nonneg hdelta (mul_nonneg hL (abs_nonneg _))
  have hDy : 0 ≤ Dy := add_nonneg hdelta (mul_nonneg hL (abs_nonneg _))
  have hxclose (j : Fin r) : |Theta x j - ThetaNet i q.1 j| ≤ Dx := by
    calc
      |Theta x j - ThetaNet i q.1 j| =
          |(Theta x j - ThetaNet i x j) +
            (ThetaNet i x j - ThetaNet i q.1 j)| := by ring_nf
      _ ≤ |Theta x j - ThetaNet i x j| +
          |ThetaNet i x j - ThetaNet i q.1 j| := abs_add_le _ _
      _ ≤ delta + L * |x - q.1| := add_le_add (hi x hx j) (hnetLip i x q.1 j)
  have hyclose (j : Fin r) : |Theta y j - ThetaNet i q.2 j| ≤ Dy := by
    calc
      |Theta y j - ThetaNet i q.2 j| =
          |(Theta y j - ThetaNet i y j) +
            (ThetaNet i y j - ThetaNet i q.2 j)| := by ring_nf
      _ ≤ |Theta y j - ThetaNet i y j| +
          |ThetaNet i y j - ThetaNet i q.2 j| := abs_add_le _ _
      _ ≤ delta + L * |y - q.2| := add_le_add (hi y hy j) (hnetLip i y q.2 j)
  have hemp := abs_postKickFixedCurveEmpiricalCovarianceKernel_sub_le
    hn Theta (ThetaNet i) rows hrows hDx hDy hxclose hyclose
  have hpop := abs_postKickPopulationGaussianCovarianceKernel_sub_le
    hr Theta (ThetaNet i) hH hDx hDy
      (hbound Theta hTheta x hx) (hbound Theta hTheta y hy)
      (hnetBound i q.1 hqx) (hnetBound i q.2 hqy) hxclose hyclose
  unfold postKickFixedCurveCovarianceKernelDeviation
  calc
    |(postKickFixedCurveEmpiricalCovarianceKernel Theta rows x y -
        postKickPopulationGaussianCovarianceKernel r Theta x y)| ≤
      |postKickFixedCurveEmpiricalCovarianceKernel Theta rows x y -
        postKickFixedCurveEmpiricalCovarianceKernel (ThetaNet i) rows q.1 q.2| +
      |postKickFixedCurveCovarianceKernelDeviation (ThetaNet i) rows q.1 q.2| +
      |postKickPopulationGaussianCovarianceKernel r (ThetaNet i) q.1 q.2 -
        postKickPopulationGaussianCovarianceKernel r Theta x y| := by
          calc
            _ = |(postKickFixedCurveEmpiricalCovarianceKernel Theta rows x y -
                postKickFixedCurveEmpiricalCovarianceKernel (ThetaNet i) rows q.1 q.2) +
              postKickFixedCurveCovarianceKernelDeviation (ThetaNet i) rows q.1 q.2 +
              (postKickPopulationGaussianCovarianceKernel r (ThetaNet i) q.1 q.2 -
                postKickPopulationGaussianCovarianceKernel r Theta x y)| := by
                  congr 1
                  unfold postKickFixedCurveCovarianceKernelDeviation
                  ring
            _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ R * (Dx + Dy) + epsilon + (H / 3) * (Dx + Dy) := by
      gcongr
      · exact hgrid i q hq
      · simpa only [abs_sub_comm] using hpop
    _ = epsilon + (R + H / 3) * (Dx + Dy) := by ring
    _ ≤ epsilon + (R + H / 3) * (2 * delta + L * (4 / N)) := by
      have hcoef : 0 ≤ R + H / 3 := by
        let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        have hR : 0 ≤ R :=
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hrows k0)
        positivity
      have hdist : Dx + Dy ≤ 2 * delta + L * (4 / N) := by
        dsimp only [Dx, Dy]
        calc
          (delta + L * |x - q.1|) + (delta + L * |y - q.2|) =
            2 * delta + L * (|x - q.1| + |y - q.2|) := by ring
          _ ≤ 2 * delta + L * (4 / N) := by gcongr
      simpa only [add_comm] using
        add_le_add_left (mul_le_mul_of_nonneg_left hdist hcoef) epsilon

end

end MMNNTrain
