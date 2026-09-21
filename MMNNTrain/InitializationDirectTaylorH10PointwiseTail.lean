import MMNNTrain.BoundedIntervalSobolev10Embedding
import MMNNTrain.InitializationDirectTaylorH10Operator

/-!
Pointwise `C^8` consequences of the direct-Taylor `H^10` remainder tail.

The direct-Taylor remainder already has a native smooth-core Hilbert--Schmidt
certificate.  This file applies the local smooth-core Sobolev embedding before
any random-amplitude aggregation: every derivative through order eight of a
single standardized remainder column, and the finite family of all columns,
are controlled by that certificate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Every derivative through order eight of one standardized direct-Taylor
remainder column is bounded by three times its native `H^10` jet norm. -/
theorem norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorRemainder_le_three_mul
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n)
    (M : ℕ) (hM : 10 ≤ M) (j : Fin 9) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv j.1
      (sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M) x‖ ≤
      3 * ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn e q k M hM‖ := by
  simpa only [sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn,
    sourceInitialAmplitudeDirectTaylorRemainderH10Jet, normalizedIntervalH10Norm] using
    (norm_iteratedDeriv_le_three_mul_normalizedIntervalH10Norm
      (sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M)
      (sourceInitialAmplitudeDirectTaylorRemainderContDiff
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM) j hx)

/-- The finite Hilbert--Schmidt envelope of the order-`j` pointwise
direct-Taylor remainder columns at one point of the source interval. -/
def sourceInitialAmplitudeDirectTaylorRemainderC8HSNorm {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (j : Fin 9) (x : ℝ) : ℝ :=
  √(∑ qk : Option (Fin r) × Fin n,
    ‖iteratedDeriv j.1
      (sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 qk.1 qk.2 M) x‖ ^ 2)

/-- The finite pointwise derivative envelope is at most three times the
native direct-Taylor `H^10` Hilbert--Schmidt remainder certificate. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderC8HSNorm_le_three_mul
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (j : Fin 9) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    sourceInitialAmplitudeDirectTaylorRemainderC8HSNorm e M hM j x ≤
      3 * sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM := by
  unfold sourceInitialAmplitudeDirectTaylorRemainderC8HSNorm
    sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm
  have hsq :
      (∑ qk : Option (Fin r) × Fin n,
        ‖iteratedDeriv j.1
          (sourceInitialAmplitudeDirectTaylorRemainderFunction
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 qk.1 qk.2 M) x‖ ^ 2) ≤
        (3 * √(∑ k : Fin n,
          ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k‖ ^ 2)) ^ 2 := by
    calc
      (∑ qk : Option (Fin r) × Fin n,
        ‖iteratedDeriv j.1
          (sourceInitialAmplitudeDirectTaylorRemainderFunction
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 qk.1 qk.2 M) x‖ ^ 2) ≤
          ∑ qk : Option (Fin r) × Fin n,
            (3 * ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn
              e qk.1 qk.2 M hM‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro qk _
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
          (norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorRemainder_le_three_mul
            e qk.1 qk.2 M hM j hx)
      _ = (3 * √(∑ k : Fin n,
            ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k‖ ^ 2)) ^ 2 := by
        calc
          (∑ qk : Option (Fin r) × Fin n,
            (3 * ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn
              e qk.1 qk.2 M hM‖) ^ 2) =
              9 * ∑ qk : Option (Fin r) × Fin n,
                ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetColumn
                  e qk.1 qk.2 M hM‖ ^ 2 := by
                rw [Finset.mul_sum]
                ring
          _ = 9 * ∑ k : Fin n,
              ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k‖ ^ 2 := by
                rw [Fintype.sum_prod_type, Finset.sum_comm]
                congr 1
                apply Finset.sum_congr rfl
                intro k _
                exact (sq_norm_sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn
                  e M hM k).symm
          _ = (3 * √(∑ k : Fin n,
            ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k‖ ^ 2)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt]
                · ring
                · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    √(∑ qk : Option (Fin r) × Fin n,
      ‖iteratedDeriv j.1
        (sourceInitialAmplitudeDirectTaylorRemainderFunction
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 qk.1 qk.2 M) x‖ ^ 2) ≤
        √((3 * √(∑ k : Fin n,
          ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k‖ ^ 2)) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = 3 * √(∑ k : Fin n,
          ‖sourceInitialAmplitudeDirectTaylorRemainderH10JetFieldColumn e M hM k‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
      positivity

/-- The pointwise order-`j` source field obtained by combining the
standardized direct-Taylor remainders with a raw amplitude vector. -/
def sourceInitialAmplitudeDirectTaylorRemainderSynthesis {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (xi : Fin n → ℝ)
    (q : Option (Fin r)) : ℝ → ℝ :=
  fun x ↦ ∑ k, xi k * sourceInitialAmplitudeDirectTaylorRemainderFunction
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M x

/-- At any fixed component and source point, Cauchy--Schwarz aggregates the
direct-Taylor remainder columns with the exact amplitude energy. -/
theorem norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorRemainderSynthesis_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (xi : Fin n → ℝ) (q : Option (Fin r)) (j : Fin 9) (x : ℝ) :
    ‖iteratedDeriv j.1
      (sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M xi q) x‖ ≤
      √(∑ k, xi k ^ 2) *
        sourceInitialAmplitudeDirectTaylorRemainderC8HSNorm e M hM j x := by
  have hsum : iteratedDeriv j.1
      (sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M xi q) x =
      ∑ k, xi k * iteratedDeriv j.1
        (sourceInitialAmplitudeDirectTaylorRemainderFunction
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M) x := by
    unfold sourceInitialAmplitudeDirectTaylorRemainderSynthesis
    rw [iteratedDeriv_fun_sum (n := j.1) (fun i _ ↦
      ((contDiff_const.mul (sourceInitialAmplitudeDirectTaylorRemainderContDiff
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q i M hM)).of_le
          (by exact_mod_cast (show j.1 ≤ 10 by omega))).contDiffAt)]
    apply Finset.sum_congr rfl
    intro k _
    apply iteratedDeriv_const_mul
    exact ((sourceInitialAmplitudeDirectTaylorRemainderContDiff
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM).of_le
        (by exact_mod_cast (show j.1 ≤ 10 by omega))).contDiffAt
  have hCauchy := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
    (fun k ↦ |xi k|)
    (fun k ↦ ‖iteratedDeriv j.1
      (sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M) x‖)
  have hcomponent :
      √(∑ k, ‖iteratedDeriv j.1
        (sourceInitialAmplitudeDirectTaylorRemainderFunction
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M) x‖ ^ 2) ≤
        sourceInitialAmplitudeDirectTaylorRemainderC8HSNorm e M hM j x := by
    apply Real.sqrt_le_sqrt
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (s := (Finset.univ : Finset (Option (Fin r))))
      (f := fun q' ↦ ∑ k : Fin n,
        ‖iteratedDeriv j.1
          (sourceInitialAmplitudeDirectTaylorRemainderFunction
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q' k M) x‖ ^ 2)
      (fun q' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ q)
  rw [hsum]
  calc
    ‖∑ k, xi k * iteratedDeriv j.1
        (sourceInitialAmplitudeDirectTaylorRemainderFunction
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M) x‖ ≤
        ∑ k, |xi k| * ‖iteratedDeriv j.1
          (sourceInitialAmplitudeDirectTaylorRemainderFunction
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M) x‖ := by
          calc
            ‖∑ k, xi k * iteratedDeriv j.1
                (sourceInitialAmplitudeDirectTaylorRemainderFunction
                  (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
                  (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M) x‖ ≤
                ∑ k, ‖xi k * iteratedDeriv j.1
                  (sourceInitialAmplitudeDirectTaylorRemainderFunction
                    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
                    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M) x‖ :=
              norm_sum_le _ _
            _ = ∑ k, |xi k| * ‖iteratedDeriv j.1
                (sourceInitialAmplitudeDirectTaylorRemainderFunction
                  (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
                  (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M) x‖ := by
              apply Finset.sum_congr rfl
              intro k _
              simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ √(∑ k, xi k ^ 2) * √(∑ k, ‖iteratedDeriv j.1
        (sourceInitialAmplitudeDirectTaylorRemainderFunction
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M) x‖ ^ 2) := by
          simpa only [sq_abs] using hCauchy
    _ ≤ √(∑ k, xi k ^ 2) *
        sourceInitialAmplitudeDirectTaylorRemainderC8HSNorm e M hM j x :=
      mul_le_mul_of_nonneg_left hcomponent (Real.sqrt_nonneg _)

/-- The direct-Taylor source remainder is pointwise `C^8`-small whenever
its amplitude energy and native `H^10` Hilbert--Schmidt tail are small. -/
theorem norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorRemainderSynthesis_le_three_mul
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (xi : Fin n → ℝ) (q : Option (Fin r)) (j : Fin 9) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv j.1
      (sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M xi q) x‖ ≤
      √(∑ k, xi k ^ 2) *
        (3 * sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) := by
  exact (norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorRemainderSynthesis_le
    e M hM xi q j x).trans
    (mul_le_mul_of_nonneg_left
      (sourceInitialAmplitudeDirectTaylorRemainderC8HSNorm_le_three_mul e M hM j hx)
      (Real.sqrt_nonneg _))

end

end MMNNTrain
