import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedExactScoreFiniteNetTail

/-!
# Uniform small-ball reduction on the compactified chord chart

The manuscript's five-dimensional small-ball argument uses a net at scale
`u / L` on a two-dimensional endpoint chart. This lemma isolates its finite
covering step: a pathwise Lipschitz event and one-node small-ball charges imply
a uniform existential small-ball bound. No independence between nodes, or
between the Lipschitz event and the Gaussian field, is assumed.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A pathwise Lipschitz bound transfers a small value anywhere on the
compactified endpoint square to an explicit finite grid node. -/
theorem compactifiedChordEndpointSmallBall_subset_grid_of_lipschitz
    {Ω E : Type*} [NormedAddCommGroup E] {N : ℕ} (hN : 0 < N)
    (Y : Ω → CompactifiedChordEndpoint → E) (G : Set Ω)
    {u L : ℝ} (hL : 0 ≤ L) (hmesh : L * (4 / (N : ℝ)) ≤ u / 2)
    (hLip : ∀ z ∈ G, ∀ k l : CompactifiedChordEndpoint,
      ‖Y z k - Y z l‖ ≤
        L * (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|)) :
    G ∩ {z | ∃ k : CompactifiedChordEndpoint, ‖Y z k‖ ≤ u} ⊆
      ⋃ i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
        {z | ‖Y z (compactifiedChordEndpointGridPoint hN i)‖ ≤ 3 * u / 2} := by
  intro z hz
  rcases hz with ⟨hzG, k, hk⟩
  rcases compactifiedChordEndpointGrid_covers hN k.1.1 k.2.1 k.1.2 k.2.2 with
    ⟨q, hq, _hq₁, _hq₂, hqbound⟩
  let i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N} := ⟨q, hq⟩
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  have hdist : ‖Y z k - Y z (compactifiedChordEndpointGridPoint hN i)‖ ≤ u / 2 := by
    calc
      ‖Y z k - Y z (compactifiedChordEndpointGridPoint hN i)‖ ≤
          L * (|k.1.1 - (compactifiedChordEndpointGridPoint hN i).1.1| +
            |k.1.2 - (compactifiedChordEndpointGridPoint hN i).1.2|) :=
        hLip z hzG k _
      _ ≤ L * (4 / (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hL
        simpa only [compactifiedChordEndpointGridPoint, i] using hqbound
      _ ≤ u / 2 := hmesh
  have htri : ‖Y z (compactifiedChordEndpointGridPoint hN i)‖ ≤
      ‖Y z k‖ + ‖Y z k - Y z (compactifiedChordEndpointGridPoint hN i)‖ := by
    calc
      ‖Y z (compactifiedChordEndpointGridPoint hN i)‖ =
          ‖Y z k + (Y z (compactifiedChordEndpointGridPoint hN i) - Y z k)‖ := by
        congr 1
        abel
      _ ≤ ‖Y z k‖ + ‖Y z (compactifiedChordEndpointGridPoint hN i) - Y z k‖ :=
        norm_add_le _ _
      _ = ‖Y z k‖ + ‖Y z k - Y z (compactifiedChordEndpointGridPoint hN i)‖ := by
        rw [norm_sub_rev]
  change ‖Y z (compactifiedChordEndpointGridPoint hN i)‖ ≤ 3 * u / 2
  linarith

/-- One-node small-ball charges, summed over the exact square grid, yield
the uniform chart small-ball bound on a Lipschitz good event. -/
theorem measure_compactifiedChordEndpointSmallBall_le_of_lipschitz_grid
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) {N : ℕ} (hN : 0 < N)
    (Y : Ω → CompactifiedChordEndpoint → E) (G : Set Ω)
    {u L : ℝ} (hL : 0 ≤ L) (hmesh : L * (4 / (N : ℝ)) ≤ u / 2)
    (hLip : ∀ z ∈ G, ∀ k l : CompactifiedChordEndpoint,
      ‖Y z k - Y z l‖ ≤
        L * (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|))
    (nodeFailure : ℝ≥0∞)
    (hnode : ∀ i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
      μ {z | ‖Y z (compactifiedChordEndpointGridPoint hN i)‖ ≤ 3 * u / 2} ≤
        nodeFailure) :
    μ {z | ∃ k : CompactifiedChordEndpoint, ‖Y z k‖ ≤ u} ≤
      μ Gᶜ + ((N + 1) ^ 2 : ℝ≥0∞) * nodeFailure := by
  let node : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N} → Set Ω :=
    fun i ↦ {z | ‖Y z (compactifiedChordEndpointGridPoint hN i)‖ ≤ 3 * u / 2}
  have hbound := measure_le_compl_add_sum_of_inter_subset_iUnion
    μ G {z | ∃ k : CompactifiedChordEndpoint, ‖Y z k‖ ≤ u}
      node (fun _ ↦ nodeFailure)
      (compactifiedChordEndpointSmallBall_subset_grid_of_lipschitz
        hN Y G hL hmesh hLip) (fun i ↦ hnode i)
  simpa only [node, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_compactifiedChordEndpointFiniteNet hN, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one] using hbound

/-- A two-dimensional chart net with `N + 1 ≤ 16 L / u` turns a fifth-power
one-node Gaussian charge into the manuscript's cubic uniform charge. -/
theorem measure_compactifiedChordEndpointSmallBall_le_cubic_of_lipschitz_grid
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) {N : ℕ} (hN : 0 < N)
    (Y : Ω → CompactifiedChordEndpoint → E) (G : Set Ω)
    {u L c : ℝ} (hu : 0 < u) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hmesh : L * (4 / (N : ℝ)) ≤ u / 2)
    (hNupper : ((N + 1 : ℕ) : ℝ) ≤ 16 * L / u)
    (hLip : ∀ z ∈ G, ∀ k l : CompactifiedChordEndpoint,
      ‖Y z k - Y z l‖ ≤
        L * (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|))
    (hnode : ∀ i : {p : ℝ × ℝ // p ∈ compactifiedChordEndpointGrid N},
      μ {z | ‖Y z (compactifiedChordEndpointGridPoint hN i)‖ ≤ 3 * u / 2} ≤
        ENNReal.ofReal (c * u ^ 5)) :
    μ {z | ∃ k : CompactifiedChordEndpoint, ‖Y z k‖ ≤ u} ≤
      μ Gᶜ + ENNReal.ofReal (256 * c * L ^ 2 * u ^ 3) := by
  have hbase := measure_compactifiedChordEndpointSmallBall_le_of_lipschitz_grid
    μ hN Y G hL hmesh hLip (ENNReal.ofReal (c * u ^ 5)) hnode
  have hcard : (((N + 1 : ℕ) : ℝ) ^ 2) ≤ (16 * L / u) ^ 2 := by
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr hNupper
  have hcharge : (((N + 1 : ℕ) : ℝ) ^ 2) * (c * u ^ 5) ≤
      256 * c * L ^ 2 * u ^ 3 := by
    calc
      (((N + 1 : ℕ) : ℝ) ^ 2) * (c * u ^ 5) ≤
          (16 * L / u) ^ 2 * (c * u ^ 5) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 256 * c * L ^ 2 * u ^ 3 := by field_simp; ring
  have hchargeENN : ((N + 1) ^ 2 : ℝ≥0∞) * ENNReal.ofReal (c * u ^ 5) ≤
      ENNReal.ofReal (256 * c * L ^ 2 * u ^ 3) := by
    have hcast : ((N + 1) ^ 2 : ℝ≥0∞) =
        ENNReal.ofReal ((((N + 1 : ℕ) : ℝ) ^ 2)) := by norm_cast
    rw [hcast, ← ENNReal.ofReal_mul (by positivity :
      0 ≤ (((N + 1 : ℕ) : ℝ) ^ 2))]
    exact ENNReal.ofReal_le_ofReal hcharge
  exact hbase.trans (add_le_add le_rfl hchargeENN)

/-- The canonical mesh `ceil (8 L / u)` simultaneously resolves the covering
scale and the quadratic net-cardinality bound whenever `u ≤ L`. -/
theorem compactifiedFiveSmallBallCanonicalNet_calibration
    {u L : ℝ} (hu : 0 < u) (huL : u ≤ L) :
    0 < Nat.ceil (8 * L / u) ∧
      L * (4 / (Nat.ceil (8 * L / u) : ℝ)) ≤ u / 2 ∧
      ((Nat.ceil (8 * L / u) + 1 : ℕ) : ℝ) ≤ 16 * L / u := by
  have hL : 0 < L := lt_of_lt_of_le hu huL
  have ht : 0 ≤ 8 * L / u := by positivity
  have hmeshLower : 8 * L / u ≤ (Nat.ceil (8 * L / u) : ℝ) := Nat.le_ceil _
  have hmeshUpper : (Nat.ceil (8 * L / u) : ℝ) < 8 * L / u + 1 :=
    Nat.ceil_lt_add_one ht
  have hN : 0 < Nat.ceil (8 * L / u) := Nat.ceil_pos.mpr (by positivity)
  have hNreal : 0 < (Nat.ceil (8 * L / u) : ℝ) := by exact_mod_cast hN
  have hscaled : 8 * L ≤ (Nat.ceil (8 * L / u) : ℝ) * u := by
    exact (div_le_iff₀ hu).mp hmeshLower
  have hmesh : L * (4 / (Nat.ceil (8 * L / u) : ℝ)) ≤ u / 2 := by
    calc
      L * (4 / (Nat.ceil (8 * L / u) : ℝ)) =
          4 * L / (Nat.ceil (8 * L / u) : ℝ) := by ring
      _ ≤ u / 2 := (div_le_iff₀ hNreal).mpr (by nlinarith [hscaled])
  have hratio : 1 ≤ 8 * L / u := (le_div_iff₀ hu).mpr (by nlinarith)
  have hdouble : 16 * L / u = 2 * (8 * L / u) := by ring
  refine ⟨hN, hmesh, ?_⟩
  push_cast
  rw [hdouble]
  nlinarith [hmeshUpper, hratio]

/-- The cubic uniform small-ball bound at the explicit manuscript-scale mesh.
Only the pathwise Lipschitz event and the Gaussian one-node estimates remain. -/
theorem measure_compactifiedChordEndpointSmallBall_le_cubic_canonical
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (Y : Ω → CompactifiedChordEndpoint → E) (G : Set Ω)
    {u L c : ℝ} (hu : 0 < u) (huL : u ≤ L) (hc : 0 ≤ c)
    (hLip : ∀ z ∈ G, ∀ k l : CompactifiedChordEndpoint,
      ‖Y z k - Y z l‖ ≤
        L * (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|))
    (hnode : ∀ i : {p : ℝ × ℝ //
        p ∈ compactifiedChordEndpointGrid (Nat.ceil (8 * L / u))},
      μ {z | ‖Y z (compactifiedChordEndpointGridPoint
        (compactifiedFiveSmallBallCanonicalNet_calibration hu huL).1 i)‖ ≤
          3 * u / 2} ≤ ENNReal.ofReal (c * u ^ 5)) :
    μ {z | ∃ k : CompactifiedChordEndpoint, ‖Y z k‖ ≤ u} ≤
      μ Gᶜ + ENNReal.ofReal (256 * c * L ^ 2 * u ^ 3) := by
  rcases compactifiedFiveSmallBallCanonicalNet_calibration hu huL with
    ⟨hN, hmesh, hNupper⟩
  exact measure_compactifiedChordEndpointSmallBall_le_cubic_of_lipschitz_grid
    μ hN Y G hu (le_trans hu.le huL) hc hmesh hNupper hLip hnode

end

end MMNNTrain
