import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCoefficientGrid

/-!
# An explicit finite Euclidean hidden-site ball grid

The indexed product grid has a cardinality formula and covers the Euclidean
ball of radius `R` at any positive mesh `ε`.  Its coordinate step is
`ε / (r + 1)`, avoiding a special case in dimension zero.
-/

namespace MMNNTrain

noncomputable section

/-- The coordinate step for a hidden-site ball grid. -/
def hiddenSiteBallGridStep (r : ℕ) (ε : ℝ) : ℝ := ε / (r + 1 : ℝ)

/-- The number of intervals needed across `[-R,R]` in each coordinate. -/
def hiddenSiteBallGridResolution (r : ℕ) (R ε : ℝ) : ℕ :=
  Nat.ceil (2 * R / hiddenSiteBallGridStep r ε)

/-- The explicit index set, with one finite coordinate choice per hidden coordinate. -/
abbrev hiddenSiteBallGridIndex (r : ℕ) (R ε : ℝ) :=
  analyticCoefficientGridIndex r (hiddenSiteBallGridResolution r R ε)

/-- The hidden-site vector selected by a grid index. -/
def hiddenSiteBallGridNode (r : ℕ) (R ε : ℝ)
    (u : hiddenSiteBallGridIndex r R ε) : Fin r → ℝ :=
  fun i ↦ -R + hiddenSiteBallGridStep r ε * (u i : ℝ)

/-- Exact cardinality of the indexed grid, including dimension zero. -/
theorem hiddenSiteBallGridIndex_card (r : ℕ) (R ε : ℝ) :
    Fintype.card (hiddenSiteBallGridIndex r R ε) =
      (hiddenSiteBallGridResolution r R ε + 1) ^ r :=
  card_analyticCoefficientGridIndex r (hiddenSiteBallGridResolution r R ε)

/-- A Euclidean ball is contained in the coordinate box of the same radius. -/
private theorem hiddenSiteBall_coordinate_abs_le
    {r : ℕ} {R : ℝ} (hR : 0 ≤ R) (z : Fin r → ℝ)
    (hz : ∑ i, z i ^ 2 ≤ R ^ 2) (i : Fin r) : |z i| ≤ R := by
  have hi : z i ^ 2 ≤ R ^ 2 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)).trans hz
  have hneg : -R ≤ z i := by nlinarith [sq_nonneg (z i + R)]
  have hpos : z i ≤ R := by nlinarith [sq_nonneg (z i - R)]
  exact abs_le.mpr ⟨hneg, hpos⟩

/-- The explicit grid covers every Euclidean hidden-site ball, with the
distance expressed in the coordinate norm used by matrix-field moduli. -/
theorem exists_hiddenSiteBallGridNode_dist_le
    {r : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (z : Fin r → ℝ) (hz : ∑ i, z i ^ 2 ≤ R ^ 2) :
    ∃ u : hiddenSiteBallGridIndex r R ε,
      Real.sqrt (∑ i, (z i - hiddenSiteBallGridNode r R ε u i) ^ 2) ≤ ε := by
  let step := hiddenSiteBallGridStep r ε
  let L := hiddenSiteBallGridResolution r R ε
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 z
  have hstep : 0 < step := by
    dsimp [step, hiddenSiteBallGridStep]
    positivity
  have hceil : 2 * R / step ≤ (L : ℝ) := by
    dsimp [L, hiddenSiteBallGridResolution]
    exact Nat.le_ceil _
  have hreach : 2 * R ≤ step * (L : ℝ) := by
    have := (div_le_iff₀ hstep).mp hceil
    nlinarith
  have hcoord (i : Fin r) : |x i| ≤ R := by
    simpa [x] using hiddenSiteBall_coordinate_abs_le hR z hz i
  obtain ⟨u, hu⟩ := exists_analyticCoefficientGridCenter_norm_sub_le
    r L hstep hreach x hcoord
  have hsqrt_le : Real.sqrt (r : ℝ) ≤ (r + 1 : ℝ) := by
    have hsqr := Real.sq_sqrt (Nat.cast_nonneg r)
    have hnonneg := Real.sqrt_nonneg (r : ℝ)
    have hrnonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [sq_nonneg (r : ℝ)]
  have hmesh : Real.sqrt (r : ℝ) * step ≤ ε := by
    calc
      Real.sqrt (r : ℝ) * step ≤ (r + 1 : ℝ) * step :=
        mul_le_mul_of_nonneg_right hsqrt_le hstep.le
      _ = ε := by
        dsimp [step, hiddenSiteBallGridStep]
        field_simp
  refine ⟨u, ?_⟩
  have hnorm : Real.sqrt
      (∑ i, (z i - hiddenSiteBallGridNode r R ε u i) ^ 2) =
      ‖x - analyticCoefficientGridCenter r L R step u‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rfl
  rw [hnorm]
  exact hu.trans hmesh

#print axioms exists_hiddenSiteBallGridNode_dist_le

end

end MMNNTrain
