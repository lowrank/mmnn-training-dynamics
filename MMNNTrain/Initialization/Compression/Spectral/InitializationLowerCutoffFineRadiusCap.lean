import MMNNTrain.Initialization.Compression.Spectral.InitializationLowerCutoffFiniteRankAmplitudeTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCanonicalHilbertSchmidtRadius

/-!
# Sharper lower-cutoff amplitude radius on the canonical schedule

The previous fortieth-power bound is enough for the null-field Markov charge
but too coarse after multiplication by the small-sector source amplitude.
Here the three actual subpower factors of the finite-rank Gaussian quantile
give a hundredth-power radius without changing its failure allocation.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- Three factors bounded by `X` put the finite-rank Gaussian amplitude
radius below `X²` once `X ≥ 4`. -/
theorem initializationLowerCutoffFiniteRankGaussianRadius_le_square
    (r M : ℕ) (delta X : ℝ) (hX : 4 ≤ X)
    (hrank : ((r + 1 : ℕ) : ℝ) ≤ X)
    (hdegree : ((M + 1 : ℕ) : ℝ) ≤ X)
    (hlogNonneg : 0 ≤ Real.log delta⁻¹ + 1 / 2)
    (hlog : Real.log delta⁻¹ + 1 / 2 ≤ X) :
    initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤ X ^ 2 := by
  let a : ℝ := ((r + 1 : ℕ) : ℝ)
  let b : ℝ := ((M + 1 : ℕ) : ℝ)
  let d : ℝ := Real.log delta⁻¹ + 1 / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hXnonneg : 0 ≤ X := by linarith
  have hrad : 0 ≤ (4 / 3 : ℝ) * (a * b) * d := by positivity
  have hprod : (4 / 3 : ℝ) * (a * b) * d ≤ (4 / 3 : ℝ) * X ^ 3 := by
    calc
      (4 / 3 : ℝ) * (a * b) * d ≤ (4 / 3 : ℝ) * (X * X) * X := by gcongr
      _ = (4 / 3 : ℝ) * X ^ 3 := by ring
  have hX4 : 4 * X ^ 3 ≤ X ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) (pow_nonneg hXnonneg 3)]
  have hXsq : 4 ≤ X ^ 2 := by nlinarith
  have hX4sq : 4 * X ^ 2 ≤ X ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : 0 ≤ X ^ 2 - 4))
      (sq_nonneg X)]
  have hfit : (4 / 3 : ℝ) * X ^ 3 ≤ (X ^ 2 - 1) ^ 2 := by
    nlinarith [hX4, hX4sq]
  have hsqrt : Real.sqrt ((4 / 3 : ℝ) * (a * b) * d) ≤ X ^ 2 - 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · nlinarith
    · exact hprod.trans hfit
  unfold initializationLowerCutoffFiniteRankGaussianRadius
  have hcast : (((r + 1) * (M + 1) : ℕ) : ℝ) = a * b := by
    simp only [a, b, Nat.cast_mul]
  rw [hcast]
  have hradEq : (4 * (a * b) / 3) * (Real.log delta⁻¹ + 1 / 2) =
      (4 / 3) * (a * b) * d := by
    dsimp only [d]
    ring
  rw [hradEq]
  linarith

/-- On the actual logarithmic-rank and direct-Taylor schedules, the exposed
lower-cutoff Gaussian amplitude radius is eventually at most `n^(1/100)`. -/
theorem eventually_positiveFineLowerCutoffFiniteRankRadius_le_hundredthPower
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      initializationLowerCutoffFiniteRankGaussianRadius r M (q / 4) ≤
        (n : ℝ) ^ ((1 : ℝ) / 100) := by
  have hdegree := eventually_positiveStrictLocalizedCanonicalDegree_le_twoHundredthPower hR hD
  have hrank := eventually_logarithmicHiddenRank_succ_le_subpower R
    (1 / 200) (by norm_num)
  have hlog := eventually_scheduledFiniteRankGaussianLog_le_subpower D
    (1 / 200) (by norm_num)
  have hqSmall := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) zero_lt_one
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) ^ ((1 : ℝ) / 200) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4)
  filter_upwards [hdegree, hrank, hlog, hqSmall, hlarge, eventually_gt_atTop 1] with
    n hdegree hrank hlog hqSmall hlarge hn
  dsimp only at hdegree ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let X := (n : ℝ) ^ ((1 : ℝ) / 200)
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have hdeltaOne : delta ≤ 1 := by dsimp only [delta]; linarith
  have hinv : (1 : ℝ) ≤ delta⁻¹ := (one_le_inv₀ hdelta).2 hdeltaOne
  have hlogNonneg : 0 ≤ Real.log delta⁻¹ + 1 / 2 := by
    have hlog' : 0 ≤ Real.log delta⁻¹ := Real.log_nonneg hinv
    linarith
  have hbound : initializationLowerCutoffFiniteRankGaussianRadius r M delta ≤ X ^ 2 :=
    initializationLowerCutoffFiniteRankGaussianRadius_le_square r M delta X hlarge
      (by simpa only [r, X] using hrank)
      (by simpa only [r, delta, q, M, X] using hdegree)
      hlogNonneg (by simpa only [delta, q, X] using hlog)
  have hnreal : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : X ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 100) := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnreal]
    congr 1
    ring
  simpa only [r, q, delta, M, hpow] using hbound

/-- The lower-cutoff amplitude cap times the adaptive cutoff-band map radius
decays at the four-hundredth power on the canonical schedule. -/
theorem eventually_positiveFineLowerCutoffRadius_mul_cutoffBandHS_le
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      initializationLowerCutoffFiniteRankGaussianRadius r M (q / 4) *
          positiveFineAdaptiveCutoffBandHilbertSchmidtRadius target R D lambda n ≤
        20 * (n : ℝ) ^ (-(1 : ℝ) / 400) := by
  have hrad := eventually_positiveFineLowerCutoffFiniteRankRadius_le_hundredthPower hR hD
  have hhs := eventually_positiveFineAdaptiveCutoffBandHilbertSchmidtRadius_le
    target hR hD lambda
  filter_upwards [hrad, hhs, eventually_ge_atTop 2] with n hrad hhs hn
  dsimp only at hrad hhs ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let radius := initializationLowerCutoffFiniteRankGaussianRadius r M (q / 4)
  let rho := positiveFineAdaptiveCutoffBandHilbertSchmidtRadius target R D lambda n
  have hrad' : radius ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
    simpa only [radius, r, q, M] using hrad
  have hhs' : rho ≤ 20 * Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 40)) /
      (n : ℝ) ^ ((1 : ℝ) / 40) := by
    change rho ≤ 20 * Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 40)) /
      (n : ℝ) ^ ((1 : ℝ) / 40) at hhs
    exact hhs
  have hradiusNonneg : 0 ≤ radius := by
    unfold radius initializationLowerCutoffFiniteRankGaussianRadius
    positivity
  have hupperNonneg : 0 ≤
      20 * Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 40)) /
        (n : ℝ) ^ ((1 : ℝ) / 40) := by positivity
  have hnreal : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hidentity :
      (n : ℝ) ^ ((1 : ℝ) / 100) *
          (20 * Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 40)) /
            (n : ℝ) ^ ((1 : ℝ) / 40)) =
        20 * (n : ℝ) ^ (-(1 : ℝ) / 400) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnreal.le]
    calc
      (n : ℝ) ^ ((1 : ℝ) / 100) *
          (20 * (n : ℝ) ^ ((1 : ℝ) / 40 * (1 / 2)) /
            (n : ℝ) ^ ((1 : ℝ) / 40)) =
        20 * ((n : ℝ) ^ ((1 : ℝ) / 100) *
          (n : ℝ) ^ ((1 : ℝ) / 40 * (1 / 2)) /
            (n : ℝ) ^ ((1 : ℝ) / 40)) := by ring
      _ = 20 * (n : ℝ) ^ (-(1 : ℝ) / 400) := by
        rw [← Real.rpow_add hnreal, ← Real.rpow_sub hnreal]
        congr 1
        norm_num
  calc
    radius * rho ≤ radius *
        (20 * Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 40)) /
          (n : ℝ) ^ ((1 : ℝ) / 40)) :=
      mul_le_mul_of_nonneg_left hhs' hradiusNonneg
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) *
        (20 * Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 40)) /
          (n : ℝ) ^ ((1 : ℝ) / 40)) :=
      mul_le_mul_of_nonneg_right hrad' hupperNonneg
    _ = 20 * (n : ℝ) ^ (-(1 : ℝ) / 400) := hidentity

#print axioms initializationLowerCutoffFiniteRankGaussianRadius_le_square
#print axioms eventually_positiveFineLowerCutoffFiniteRankRadius_le_hundredthPower
#print axioms eventually_positiveFineLowerCutoffRadius_mul_cutoffBandHS_le

end

end MMNNTrain
