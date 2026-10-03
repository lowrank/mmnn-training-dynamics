import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceRaw
import MMNNTrain.Model.MathematicalAdapters.CompactifiedChordFiniteGrid
import MMNNTrain.Initialization.EntryEvent.InitializationAllHiddenWeightRowEnergyTail
import MMNNTrain.Model.Calculus.HiddenCurveLipschitz
import Mathlib.Analysis.Calculus.MeanValue

/-!
The deterministic compactified-source modulus for the fixed-environment
Gaussian hidden-chord kernel.

On unit-frequency support, a squared-energy cap for every hidden-weight row
controls the kernel on the source square.  This is the continuum half of the
common-environment reference comparison: a separate two-sided finite-grid
concentration theorem is still required to compare grid values with their
deterministic reference.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The scalar Gaussian damping map is `a / 4`-Lipschitz on the nonnegative
half-line when `a` is nonnegative. -/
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
      Real.exp (-(a * t / 2)) * (a / 2) / 2 = (a / 4) *
          Real.exp (-(a * t / 2)) := by ring
      _ ≤ (a / 4) * 1 := by gcongr
      _ = a / 4 := by ring
  have huIcc : u ∈ Icc (0 : ℝ) (max u v) := ⟨hu, le_max_left _ _⟩
  have hvIcc : v ∈ Icc (0 : ℝ) (max u v) := ⟨hv, le_max_right _ _⟩
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := f) (s := Icc (0 : ℝ) (max u v))
    (fun t _ ↦ (hderiv t).differentiableAt) hbound (convex_Icc _ _) huIcc hvIcc
  have hdist : ‖v - u‖ = |u - v| := by
    rw [Real.norm_eq_abs, abs_sub_comm]
  calc
    |Real.exp (-(a * u / 2)) / 2 - Real.exp (-(a * v / 2)) / 2| =
        |f v - f u| := by
      dsimp only [f]
      rw [abs_sub_comm]
    _ = ‖f v - f u‖ := (Real.norm_eq_abs _).symm
    _ ≤ (a / 4) * ‖v - u‖ := hmean
    _ = (a / 4) * |u - v| := by rw [hdist]

/-- On unit-frequency support, a hidden-coordinate chord is bounded by the
row's absolute-weight sum. -/
private theorem abs_hiddenCoordinateChord_le_rowAbsWeightSum
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y| ≤
      |x - y| * ∑ j, |trainable.hiddenWeight i j| :=
  abs_hiddenCoordinate_sub_le_weighted_sum_of_abs_innerFrequency_le_one
    fixed trainable i x y hfrequency

/-- A hidden-row energy cap controls the square of its absolute-weight sum. -/
private theorem rowAbsWeightSum_sq_le_dimension_mul_energy
    {n r : ℕ} (trainable : TrainableParameters n r) (i : Fin r) {tau : ℝ}
    (henergy : ∑ j, |trainable.hiddenWeight i j| ^ 2 ≤ tau) :
    (∑ j, |trainable.hiddenWeight i j|) ^ 2 ≤ (n : ℝ) * tau := by
  have hCauchy := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j : Fin n ↦ |trainable.hiddenWeight i j|)
  calc
    (∑ j, |trainable.hiddenWeight i j|) ^ 2 ≤
        (n : ℝ) * ∑ j, |trainable.hiddenWeight i j| ^ 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using hCauchy
    _ ≤ (n : ℝ) * tau := by gcongr

/-- A simultaneous hidden-row energy cap gives a Lipschitz bound for the
squared hidden-chord energy on the compactified source square. -/
private theorem abs_hiddenChordEnergy_sub_le_of_rowEnergy
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    {tau : ℝ} (htau : 0 ≤ tau)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (henergy : ∀ i, ∑ j, |trainable.hiddenWeight i j| ^ 2 ≤ tau)
    {x y x' y' : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hx' : x' ∈ Icc (-1 : ℝ) 1) (hy' : y' ∈ Icc (-1 : ℝ) 1) :
    |(∑ i, (hiddenCoordinate fixed trainable i x -
        hiddenCoordinate fixed trainable i y) ^ 2) -
      ∑ i, (hiddenCoordinate fixed trainable i x' -
        hiddenCoordinate fixed trainable i y') ^ 2| ≤
      4 * (r : ℝ) * (n : ℝ) * tau * (|x - x'| + |y - y'|) := by
  let L : Fin r → ℝ := fun i ↦ ∑ j, |trainable.hiddenWeight i j|
  let C : ℝ → ℝ → Fin r → ℝ := fun u v i ↦
    hiddenCoordinate fixed trainable i u - hiddenCoordinate fixed trainable i v
  let delta : ℝ := |x - x'| + |y - y'|
  have hLnonneg (i : Fin r) : 0 ≤ L i := by
    dsimp only [L]
    exact Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hLsq (i : Fin r) : L i ^ 2 ≤ (n : ℝ) * tau := by
    dsimp only [L]
    exact rowAbsWeightSum_sq_le_dimension_mul_energy trainable i (henergy i)
  have hdelta : 0 ≤ delta := by
    dsimp only [delta]
    positivity
  have hdimensionEnergy : 0 ≤ (n : ℝ) * tau :=
    mul_nonneg (Nat.cast_nonneg n) htau
  have hchord (i : Fin r) {u v : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
      (hv : v ∈ Icc (-1 : ℝ) 1) : |C u v i| ≤ 2 * L i := by
    dsimp only [C]
    calc
      |hiddenCoordinate fixed trainable i u - hiddenCoordinate fixed trainable i v| ≤
          |u - v| * L i := by
        dsimp only [L]
        exact abs_hiddenCoordinateChord_le_rowAbsWeightSum fixed trainable i u v hfrequency
      _ ≤ 2 * L i := by
        have huv : |u - v| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
        gcongr
  have hchordSub (i : Fin r) : |C x y i - C x' y' i| ≤ delta * L i := by
    have hfirst : |hiddenCoordinate fixed trainable i x -
        hiddenCoordinate fixed trainable i x'| ≤ |x - x'| * L i := by
      dsimp only [L]
      exact abs_hiddenCoordinateChord_le_rowAbsWeightSum fixed trainable i x x' hfrequency
    have hsecond : |hiddenCoordinate fixed trainable i y -
        hiddenCoordinate fixed trainable i y'| ≤ |y - y'| * L i := by
      dsimp only [L]
      exact abs_hiddenCoordinateChord_le_rowAbsWeightSum fixed trainable i y y' hfrequency
    calc
      |C x y i - C x' y' i| =
          |(hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i x') -
            (hiddenCoordinate fixed trainable i y - hiddenCoordinate fixed trainable i y')| := by
        dsimp only [C]
        congr 1
        ring
      _ ≤ |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i x'| +
          |hiddenCoordinate fixed trainable i y - hiddenCoordinate fixed trainable i y'| :=
        calc
          |(hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i x') -
              (hiddenCoordinate fixed trainable i y - hiddenCoordinate fixed trainable i y')| =
              |(hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i x') +
                -(hiddenCoordinate fixed trainable i y - hiddenCoordinate fixed trainable i y')| :=
              by rw [sub_eq_add_neg]
          _ ≤ |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i x'| +
              |-(hiddenCoordinate fixed trainable i y - hiddenCoordinate fixed trainable i y')| :=
              abs_add_le _ _
          _ = |hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i x'| +
              |hiddenCoordinate fixed trainable i y - hiddenCoordinate fixed trainable i y'| := by
              rw [abs_neg]
      _ ≤ |x - x'| * L i + |y - y'| * L i := by gcongr
      _ = delta * L i := by
        dsimp only [delta]
        ring
  have hterm (i : Fin r) :
      |(C x y i) ^ 2 - (C x' y' i) ^ 2| ≤ 4 * delta * ((n : ℝ) * tau) := by
    calc
      |(C x y i) ^ 2 - (C x' y' i) ^ 2| =
          |C x y i + C x' y' i| * |C x y i - C x' y' i| := by
        rw [sq_sub_sq, abs_mul]
      _ ≤ (2 * L i + 2 * L i) * (delta * L i) := by
        calc
          |C x y i + C x' y' i| * |C x y i - C x' y' i| ≤
              (2 * L i + 2 * L i) * |C x y i - C x' y' i| :=
            mul_le_mul_of_nonneg_right
              (calc
                |C x y i + C x' y' i| ≤ |C x y i| + |C x' y' i| := abs_add_le _ _
                _ ≤ 2 * L i + 2 * L i :=
                  add_le_add (hchord i hx hy) (hchord i hx' hy'))
              (abs_nonneg _)
          _ ≤ (2 * L i + 2 * L i) * (delta * L i) :=
            mul_le_mul_of_nonneg_left (hchordSub i) (by positivity)
      _ = 4 * delta * (L i) ^ 2 := by ring
      _ ≤ 4 * delta * ((n : ℝ) * tau) :=
        mul_le_mul_of_nonneg_left (hLsq i) (by positivity)
  calc
    |(∑ i, (hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y) ^ 2) -
        ∑ i, (hiddenCoordinate fixed trainable i x' -
          hiddenCoordinate fixed trainable i y') ^ 2| =
        |∑ i, ((C x y i) ^ 2 - (C x' y' i) ^ 2)| := by
      dsimp only [C]
      rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i, |(C x y i) ^ 2 - (C x' y' i) ^ 2| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ _i : Fin r, 4 * delta * ((n : ℝ) * tau) := by
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 4 * (r : ℝ) * (n : ℝ) * tau * delta := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      ring

private theorem gaussianDamping_hiddenChordEnergy_modulus
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    {a tau : ℝ} (ha : 0 ≤ a) (htau : 0 ≤ tau)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (henergy : ∀ i, ∑ j, |trainable.hiddenWeight i j| ^ 2 ≤ tau)
    {x y x' y' : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hx' : x' ∈ Icc (-1 : ℝ) 1) (hy' : y' ∈ Icc (-1 : ℝ) 1) :
    |Real.exp (-(a * (∑ i,
        (hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y) ^ 2 / 2))) /
        2 -
      Real.exp (-(a * (∑ i,
        (hiddenCoordinate fixed trainable i x' - hiddenCoordinate fixed trainable i y') ^ 2 / 2))) /
        2| ≤
      a * (r : ℝ) * (n : ℝ) * tau * (|x - x'| + |y - y'|) := by
  have henergyNonneg (u v : ℝ) : 0 ≤ ∑ i,
      (hiddenCoordinate fixed trainable i u - hiddenCoordinate fixed trainable i v) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have henergySub := abs_hiddenChordEnergy_sub_le_of_rowEnergy
    (fixed := fixed) (trainable := trainable)
    htau hfrequency henergy hx hy hx' hy'
  have hscale (u v : ℝ) :
      a * (∑ i,
        (hiddenCoordinate fixed trainable i u - hiddenCoordinate fixed trainable i v) ^ 2 / 2) =
        a * (∑ i, (hiddenCoordinate fixed trainable i u -
          hiddenCoordinate fixed trainable i v) ^ 2) / 2 := by
    rw [← Finset.sum_div]
    ring
  rw [hscale x y, hscale x' y']
  calc
    |Real.exp (-((a * (∑ i,
        (hiddenCoordinate fixed trainable i x - hiddenCoordinate fixed trainable i y) ^ 2)) / 2)) /
        2 -
      Real.exp (-((a * (∑ i,
        (hiddenCoordinate fixed trainable i x' -
          hiddenCoordinate fixed trainable i y') ^ 2)) / 2)) /
        2| ≤
        (a / 4) *
          |(∑ i, (hiddenCoordinate fixed trainable i x -
            hiddenCoordinate fixed trainable i y) ^ 2) -
          ∑ i, (hiddenCoordinate fixed trainable i x' -
            hiddenCoordinate fixed trainable i y') ^ 2| :=
      abs_gaussian_damping_sub_le ha
        (henergyNonneg x y) (henergyNonneg x' y')
    _ ≤ (a / 4) *
        (4 * (r : ℝ) * (n : ℝ) * tau * (|x - x'| + |y - y'|)) := by
      gcongr
    _ = a * (r : ℝ) * (n : ℝ) * tau *
        (|x - x'| + |y - y'|) := by ring

private theorem outerFeatureMatrixFiberGaussianChordKernel_apply_environment
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (x y : ℝ) :
    outerFeatureMatrixFiberGaussianChordKernel (outerFeatureMatrixEnvironmentTuple n r z) x y =
      Real.exp (-((outerWeightVariance r : ℝ) * ∑ i,
        (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2 / 2)) /
        2 := by
  unfold outerFeatureMatrixFiberGaussianChordKernel
  rw [outerFeatureMatrixFiberHiddenCoordinateChord_apply_environment]

/-- Under unit-frequency support and an energy cap for each hidden row, the
fixed-environment Gaussian chord kernel is Lipschitz on `[-1,1]^2`. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordKernel_modulus_of_rowEnergy
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {tau : ℝ} (htau : 0 ≤ tau)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1)
    (henergy : ∀ i, ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2 ≤ tau)
    {x y x' y' : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hx' : x' ∈ Icc (-1 : ℝ) 1) (hy' : y' ∈ Icc (-1 : ℝ) 1) :
    |outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x' y'| ≤
      (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau *
        (|x - x'| + |y - y'|) := by
  rw [outerFeatureMatrixFiberGaussianChordKernel_apply_environment,
    outerFeatureMatrixFiberGaussianChordKernel_apply_environment]
  exact gaussianDamping_hiddenChordEnergy_modulus
    (decodeInitialization z).1 (decodeInitialization z).2 (by positivity) htau
    hfrequency henergy hx hy hx' hy'

/-- Every compactified chord is within the explicit source-mesh modulus of
one endpoint-grid chord when all hidden rows satisfy the same energy cap. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordKernel_exists_mesh_close
    {n r N : ℕ} (hN : 0 < N) (z : InitializationCoordinate n r → ℝ)
    {tau : ℝ} (htau : 0 ≤ tau)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1)
    (henergy : ∀ i, ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2 ≤ tau)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∃ q ∈ compactifiedChordEndpointGrid N,
      |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2| ≤
        (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N) := by
  obtain ⟨q, hq, hq1, hq2, hqdist⟩ := compactifiedChordEndpointGrid_covers hN x hx y hy
  refine ⟨q, hq, ?_⟩
  calc
    |outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2| ≤
      (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau *
        (|x - q.1| + |y - q.2|) :=
      initialization_outerFeatureMatrixFiberGaussianChordKernel_modulus_of_rowEnergy
        z htau hfrequency henergy hx hy hq1 hq2
    _ ≤ (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N) := by
      gcongr

end

end MMNNTrain
