import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightProjectedEnergyChiSquare
import MMNNTrain.Initialization.ProbabilityBounds.InitializationFiniteUnitSphereNet
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowEnergyTail
import MMNNTrain.Initialization.Fields.Score.InitializationActualScoreProjectedEnergyReduction

/-!
# Direction-uniform projected energy of the initialized outer matrix

An explicit sphere net and the exact chi-square transform give the sharp
sample-covariance scale, up to the logarithmic row-energy truncation used for
the net transfer.  Unlike a fixed-direction estimate, the resulting good
event controls every direction simultaneously, including directions selected
from the same outer matrix.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The coordinate vector represented by a normalized sphere-grid point. -/
def finiteUnitSphereGridFunction (r : ℕ) (u : finiteUnitSphereGridIndex r) :
    Fin r → ℝ := fun i ↦ finiteUnitSphereGridPoint r u i

/-- A finite sphere net in function coordinates, for use with outer rows. -/
def finiteUnitSphereGridFunctions (r : ℕ) : Finset (Fin r → ℝ) :=
  Finset.univ.image (finiteUnitSphereGridFunction r)

theorem finiteUnitSphereGridFunction_unit {r : ℕ} (u : finiteUnitSphereGridIndex r) :
    ∑ i, finiteUnitSphereGridFunction r u i ^ 2 = 1 := by
  change ∑ i, (finiteUnitSphereGridPoint r u i) ^ 2 = 1
  rw [← EuclideanSpace.real_norm_sq_eq, norm_finiteUnitSphereGridPoint]
  norm_num

theorem finiteUnitSphereGridFunctions_card_le (r : ℕ) :
    (finiteUnitSphereGridFunctions r).card ≤ (8 * r + 1) ^ r := by
  calc
    (finiteUnitSphereGridFunctions r).card ≤ Fintype.card (finiteUnitSphereGridIndex r) := by
      rw [finiteUnitSphereGridFunctions]
      exact Finset.card_image_le
    _ ≤ (8 * r + 1) ^ r := finiteUnitSphereGridIndex_card_le r

/-- The explicit normalized grid covers the function-coordinate unit sphere. -/
theorem exists_finiteUnitSphereGridFunctions_cover
    {r : ℕ} (hr : 0 < r) (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1) :
    ∃ v ∈ finiteUnitSphereGridFunctions r,
      ∑ i, (w i - v i) ^ 2 ≤ 1 / (4 * (r : ℝ)) := by
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 w
  have hx_sq : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [x] using hw
  have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  obtain ⟨u, hu⟩ := exists_finiteUnitSphereGridPoint_sq_dist_le hr x hx
  let v := finiteUnitSphereGridFunction r u
  have hdist : ∑ i, (w i - v i) ^ 2 = ‖x - finiteUnitSphereGridPoint r u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i hi
    simp [x, v, finiteUnitSphereGridFunction]
  refine ⟨v, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  · rw [hdist]
    exact hu

/-- The Gaussian moment-generating factor at the half-domain parameter
`c = 3r/2`. -/
def initializationOuterWeightProjectedEnergyHalfMgfFactor (n r : ℕ) : ℝ :=
  (Real.sqrt (1 - (3 * (r : ℝ) / 2) * (outerWeightVariance r : ℝ)))⁻¹ ^ n

/-- The logarithmic threshold that assigns a prescribed failure budget to
all directions in the explicit sphere net. -/
def initializationOuterWeightProjectedEnergyNetThreshold
    (n r : ℕ) (δ : ℝ) : ℝ :=
  (4 / (3 * (r : ℝ))) * Real.log
    (initializationOuterWeightProjectedEnergyHalfMgfFactor n r *
      (((8 * r + 1) ^ r : ℕ) : ℝ) / δ)

/-- The event that one point of the explicit sphere net has large projected
outer-row energy. -/
def initializationOuterWeightProjectedEnergyFiniteNetBadEvent
    (n r : ℕ) (threshold : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  ⋃ u : finiteUnitSphereGridIndex r,
    {z | threshold ≤ initializationOuterWeightProjectedEnergy n r
      (finiteUnitSphereGridFunction r u) z}

theorem initializationOuterWeightProjectedEnergy_finiteNetBadEvent_measureReal_le
    (n r : ℕ) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r
        (initializationOuterWeightProjectedEnergyNetThreshold n r δ)) ≤ δ := by
  let N : ℝ := (((8 * r + 1) ^ r : ℕ) : ℝ)
  let F : ℝ := initializationOuterWeightProjectedEnergyHalfMgfFactor n r
  let T : ℝ := initializationOuterWeightProjectedEnergyNetThreshold n r δ
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hN : 0 < N := by
    dsimp [N]
    positivity
  have hvariance : (3 * (r : ℝ) / 2) * (outerWeightVariance r : ℝ) = 1 / 2 := by
    rw [outerWeightVariance_coe]
    field_simp [ne_of_gt hrReal]
  have hF : 0 < F := by
    dsimp [F, initializationOuterWeightProjectedEnergyHalfMgfFactor]
    rw [hvariance]
    positivity
  have harg : 0 < F * N / δ := by positivity
  have hc : 0 ≤ 3 * (r : ℝ) / 2 := by positivity
  have hcv : (3 * (r : ℝ) / 2) * (outerWeightVariance r : ℝ) < 1 := by
    rw [hvariance]
    norm_num
  have hnet_tail (u : finiteUnitSphereGridIndex r) :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | T ≤ initializationOuterWeightProjectedEnergy n r
          (finiteUnitSphereGridFunction r u) z} ≤ δ / N := by
    have htail := initializationOuterWeightProjectedEnergy_measureReal_ge_chernoff
      n r (Nat.ne_of_gt hr) (finiteUnitSphereGridFunction r u)
      (finiteUnitSphereGridFunction_unit u) T (3 * (r : ℝ) / 2) hc hcv
    have hcancel :
        Real.exp (-((3 * (r : ℝ) / 2) * T / 2)) * F = δ / N := by
      have hcoeff :
          (3 * (r : ℝ) / 2) * ((4 / (3 * (r : ℝ))) * Real.log (F * N / δ)) / 2 =
            Real.log (F * N / δ) := by
        have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrReal
        field_simp [hrne]
        ring
      have hT : T = (4 / (3 * (r : ℝ))) * Real.log (F * N / δ) := by
        rfl
      rw [hT, show -((3 * (r : ℝ) / 2) *
        ((4 / (3 * (r : ℝ))) * Real.log (F * N / δ)) / 2) =
          -Real.log (F * N / δ) by rw [hcoeff]]
      rw [Real.exp_neg, Real.exp_log harg]
      dsimp [F, N]
      field_simp [ne_of_gt hδ, ne_of_gt hF, ne_of_gt hN]
      exact mul_inv_cancel₀ (ne_of_gt hF)
    calc
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          {z | T ≤ initializationOuterWeightProjectedEnergy n r
            (finiteUnitSphereGridFunction r u) z} ≤
          Real.exp (-((3 * (r : ℝ) / 2) * T / 2)) * F := by
        simpa [T, F, initializationOuterWeightProjectedEnergyHalfMgfFactor] using htail
      _ = δ / N := hcancel
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r T) ≤
      ∑ u : finiteUnitSphereGridIndex r,
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | T ≤ initializationOuterWeightProjectedEnergy n r
            (finiteUnitSphereGridFunction r u) z} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _u : finiteUnitSphereGridIndex r, δ / N := by
      apply Finset.sum_le_sum
      intro u _
      exact hnet_tail u
    _ = (Fintype.card (finiteUnitSphereGridIndex r) : ℝ) * (δ / N) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * (δ / N) := by
      apply mul_le_mul_of_nonneg_right ?_ (div_nonneg hδ.le hN.le)
      calc
        (Fintype.card (finiteUnitSphereGridIndex r) : ℝ) ≤
            (((8 * r + 1) ^ r : ℕ) : ℝ) := by
          exact_mod_cast finiteUnitSphereGridIndex_card_le r
        _ = N := rfl
    _ = δ := by
      field_simp [ne_of_gt hN]

/-- A pathwise simultaneous bound for every unit direction.  It has the
chi-square sample scale plus the explicit logarithmic row-energy truncation;
the selected direction may depend arbitrarily on the same initialized matrix. -/
def initializationOuterWeightUniformProjectedEnergySharpBadEvent
    (n r : ℕ) (rowThreshold netThreshold : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ w : Fin r → ℝ, (∑ i, w i ^ 2 = 1) ∧
    2 * netThreshold + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * rowThreshold) <
      initializationOuterWeightProjectedEnergy n r w z}

theorem initializationOuterWeightUniformProjectedEnergySharp_badEvent_measureReal_le
    (n r : ℕ) (hr : 0 < r) {δ τ : ℝ}
    (hδ : 0 < δ) (hτ : 0 ≤ τ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterWeightUniformProjectedEnergySharpBadEvent n r τ
        (initializationOuterWeightProjectedEnergyNetThreshold n r δ)) ≤
      δ + 2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * τ / 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let net := finiteUnitSphereGridFunctions r
  let netBad := initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r
    (initializationOuterWeightProjectedEnergyNetThreshold n r δ)
  let rowBad := allOuterWeightRowEnergyTailEvent n r τ
  have hnet := initializationOuterWeightProjectedEnergy_finiteNetBadEvent_measureReal_le
    n r hr hδ
  have hrow := initialization_allOuterWeight_row_energy_tail_measureReal_le_two_mul_n_mul_r_mul_exp
    n r (Nat.ne_of_gt hr) hτ
  have hsubset :
      initializationOuterWeightUniformProjectedEnergySharpBadEvent n r τ
        (initializationOuterWeightProjectedEnergyNetThreshold n r δ) ⊆ rowBad ∪ netBad := by
    intro z hz
    by_contra hnot
    have hzrow : z ∉ rowBad := by
      intro hmem
      exact hnot (Or.inl hmem)
    have hznet : z ∉ netBad := by
      intro hmem
      exact hnot (Or.inr hmem)
    have hrowEnergy (l : Fin n) :
        ∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2 ≤ τ := by
      have hnot_le : ¬ τ ≤ ∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2 := by
        intro hlarge
        apply hzrow
        exact Set.mem_iUnion.mpr ⟨l, hlarge⟩
      exact le_of_lt (lt_of_not_ge hnot_le)
    have htotal : initializationOuterWeightTotalEnergy n r z ≤ (n : ℝ) * τ := by
      unfold initializationOuterWeightTotalEnergy
      calc
        ∑ l, ∑ i, z (.outerWeight l i : InitializationCoordinate n r) ^ 2 ≤
            ∑ _l : Fin n, τ := by
          apply Finset.sum_le_sum
          intro l _
          exact hrowEnergy l
        _ = (n : ℝ) * τ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcover (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1) :
        ∃ v, v ∈ net ∧ ∑ i, (w i - v i) ^ 2 ≤ 1 / (4 * (r : ℝ)) := by
      obtain ⟨v, hv, hdist⟩ := exists_finiteUnitSphereGridFunctions_cover hr w hw
      exact ⟨v, by simpa [net] using hv, hdist⟩
    have hfixed (v : Fin r → ℝ) (hv : v ∈ net) :
        initializationOuterWeightProjectedEnergy n r v z ≤
          initializationOuterWeightProjectedEnergyNetThreshold n r δ := by
      change v ∈ finiteUnitSphereGridFunctions r at hv
      change v ∈ Finset.univ.image (finiteUnitSphereGridFunction r) at hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have hnot_le :
          ¬ initializationOuterWeightProjectedEnergyNetThreshold n r δ ≤
            initializationOuterWeightProjectedEnergy n r
              (finiteUnitSphereGridFunction r u) z := by
        intro hlarge
        apply hznet
        exact Set.mem_iUnion.mpr ⟨u, hlarge⟩
      exact le_of_lt (lt_of_not_ge hnot_le)
    rcases hz with ⟨w, hw, hlarge⟩
    have hbound := initializationOuterWeightProjectedEnergy_le_of_finite_net
      z net (show 0 ≤ 1 / (4 * (r : ℝ)) by positivity) htotal hcover hfixed w hw
    exact (not_lt_of_ge (by
      simpa [net] using hbound)) hlarge
  calc
    μ.real (initializationOuterWeightUniformProjectedEnergySharpBadEvent n r τ
      (initializationOuterWeightProjectedEnergyNetThreshold n r δ)) ≤
        μ.real (rowBad ∪ netBad) := measureReal_mono hsubset
    _ ≤ μ.real rowBad + μ.real netBad := measureReal_union_le _ _
    _ ≤ 2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * τ / 2)) + δ :=
      add_le_add hrow hnet
    _ = δ + 2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * τ / 2)) := by ring

/-- The logarithmically calibrated simultaneous event has the requested
failure budget.  Half is spent on the all-row truncation and half on the
entropy-controlled sphere net. -/
theorem initializationOuterWeightUniformProjectedEnergySharp_badEvent_measureReal_le_scheduled
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (hδle : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterWeightUniformProjectedEnergySharpBadEvent n r
        (initializationAllOuterWeightRowEnergyThreshold n r δ)
        (initializationOuterWeightProjectedEnergyNetThreshold n r (δ / 2))) ≤ δ := by
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  have hnetdelta : 0 < δ / 2 := by positivity
  have hτ := initializationAllOuterWeight_rowEnergyThreshold_nonneg
    n r hn hr hδ hδle
  have hgeneral := initializationOuterWeightUniformProjectedEnergySharp_badEvent_measureReal_le
    n r hrpos hnetdelta hτ
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterWeightUniformProjectedEnergySharpBadEvent n r
          (initializationAllOuterWeightRowEnergyThreshold n r δ)
          (initializationOuterWeightProjectedEnergyNetThreshold n r (δ / 2))) ≤
      δ / 2 + 2 * (n : ℝ) * (r : ℝ) * Real.exp
        (-(3 * initializationAllOuterWeightRowEnergyThreshold n r δ / 2)) := hgeneral
    _ = δ := by
      rw [initializationAllOuterWeight_rowEnergyTail_charge_eq_half_failureBudget
        n r hn hr hδ]
      ring

/-- The exact-score quadratic spectral mass is controlled uniformly for
every unit projection on the intersection of full entry and the simultaneous
outer-row energy event.  The projection may be chosen from the same sample. -/
theorem exactScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_uniformProjectedEnergy
    {n r : ℕ} (hn : 0 < n) (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    {τ netThreshold : ℝ}
    (hgood : z ∉ initializationOuterWeightUniformProjectedEnergySharpBadEvent
      n r τ netThreshold)
    (w : Fin r → ℝ) (hw : ∑ i, w i ^ 2 = 1) (x y : ℝ) :
    ∑ k, (exactScoreProjectedHermitianMatrix_isHermitian
        (nonAmplitudeEnvironmentTuple n r z)
        (innerKernelCompactifiedChord (decodeInitialization z).1 x y) w).eigenvalues k ^ 2 ≤
      (n : ℝ)⁻¹ *
        (2 * netThreshold + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * τ)) := by
  let energyBound := 2 * netThreshold + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * τ)
  have hprojected : initializationOuterWeightProjectedEnergy n r w z ≤ energyBound := by
    by_contra hnot
    have hlarge : energyBound < initializationOuterWeightProjectedEnergy n r w z :=
      lt_of_not_ge hnot
    exact hgood ⟨w, hw, by simpa [energyBound] using hlarge⟩
  have hrows :
      ∑ l, (actualScoreProjectedOuterRow n r w z l) ^ 2 ≤ energyBound := by
    simpa only [initializationOuterWeightProjectedEnergy,
      actualScoreProjectedOuterRow] using hprojected
  have hspectral :=
    exactScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_fullEntry_and_projectedOuterRowEnergy
      hn B A W H z hentry w x y
  calc
    ∑ k, (exactScoreProjectedHermitianMatrix_isHermitian
        (nonAmplitudeEnvironmentTuple n r z)
        (innerKernelCompactifiedChord (decodeInitialization z).1 x y) w).eigenvalues k ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ l, (actualScoreProjectedOuterRow n r w z l) ^ 2 := hspectral
    _ ≤ (n : ℝ)⁻¹ * energyBound :=
      mul_le_mul_of_nonneg_left hrows (inv_nonneg.mpr (Nat.cast_nonneg n))

end

end MMNNTrain
