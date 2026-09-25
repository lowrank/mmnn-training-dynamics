import MMNNTrain.InitializationPointKernelCosineIntegral

/-!
# A residual--kernel pairing supplies a concrete sparse five-row witness

Five nonzero bare point-kernel pairings permit small one-coordinate outer
weights on five distinct rows. Their selected minor is diagonal and nonzero,
so the exact truncated point-score fiber mean has positive determinant.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Five nonzero residual--point-kernel pairings construct an interior,
strictly retained sparse-row witness for the exact fiber mean. -/
theorem det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_pairings
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (ha : Function.Injective a)
    (s : Fin 5 → Fin n) (hs : Function.Injective s)
    (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 < W)
    (hpairing : ∀ i,
      (∫ y, outerFeatureMatrixFiberInitialResidualOffset e target y *
        innerKernel fixed (x i) y ∂normalizedIntervalMeasure) ≠ 0) :
    0 < (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
      e target fixed x a W).det := by
  classical
  have ht (i : Fin 5) : ∃ t : ℝ, 0 < t ∧ t < W ∧
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed (x i) (a i) (s i) (0, Pi.single (a i) t) ≠ 0 :=
    exists_small_nonzero_outerWeight_pointScoreCoefficient_of_pairing_ne_zero
      e target htarget fixed (x i) (a i) (s i) W hW (hpairing i)
  choose t htpos htW hcoeff using ht
  let p : Fin 5 → ℝ × (Fin r → ℝ) := fun i ↦ (0, Pi.single (a i) (t i))
  let rows : Fin n → ℝ × (Fin r → ℝ) := Function.extend s p (fun _ ↦ 0)
  have hselected (i : Fin 5) : rows (s i) = p i := hs.extend_apply p (fun _ ↦ 0) i
  have hcases (k : Fin n) : rows k = 0 ∨ ∃ i, rows k = p i := by
    by_cases hk : ∃ i, s i = k
    · obtain ⟨i, rfl⟩ := hk
      exact Or.inr ⟨i, hselected i⟩
    · exact Or.inl (Function.extend_apply' p (fun _ ↦ 0) k hk)
  have hphase (k : Fin n) : (rows k).1 ∈ Set.Ioo (-Real.pi) Real.pi := by
    have hzero : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
    rcases hcases k with hz | ⟨i, hi⟩
    · simpa [hz] using hzero
    · simpa [hi, p] using hzero
  have hcapRow (j : Fin 5) (i : Fin r) : |(p j).2 i| < W := by
    by_cases hij : i = a j
    · subst i
      simpa [p, abs_of_pos (htpos j)] using htW j
    · simpa [p, hij, Pi.single_apply] using hW
  have hstrict (k : Fin n) (i : Fin r) : |(rows k).2 i| < W := by
    rcases hcases k with hz | ⟨j, hj⟩
    · simpa [hz] using hW
    · simpa [hj] using hcapRow j i
  have hsparse (i j : Fin 5) (hij : i ≠ j) :
      (rows (s j)).2 (a i) = 0 := by
    have hneq : a i ≠ a j := fun h ↦ hij (ha h)
    rw [hselected]
    simp [p, hneq]
  have hnonzero (i : Fin 5) :
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed (x i) (a i) (s i) (rows (s i)) ≠ 0 := by
    rw [hselected]
    exact hcoeff i
  exact det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_sparseMinor
    hn hr e target htarget fixed x a R W hresidual hW.le rows hphase hstrict
      s hsparse hnonzero

/-- At one point, five distinct output coordinates and rows need only one
nonzero residual--point-kernel pairing. -/
theorem det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_at_point_of_pairing
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (fixed : FixedParameters n r) (x : ℝ)
    (a : Fin 5 → Fin r) (ha : Function.Injective a)
    (s : Fin 5 → Fin n) (hs : Function.Injective s)
    (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 < W)
    (hpairing : (∫ y, outerFeatureMatrixFiberInitialResidualOffset e target y *
      innerKernel fixed x y ∂normalizedIntervalMeasure) ≠ 0) :
    0 < (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
      e target fixed (fun _ ↦ x) a W).det :=
  det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_pairings
    hn hr e target htarget fixed (fun _ ↦ x) a ha s hs R W hresidual hW
      (fun _ ↦ hpairing)

#print axioms det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_pairings
#print axioms det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_at_point_of_pairing

end

end MMNNTrain
