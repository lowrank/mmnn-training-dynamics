import MMNNTrain.Model.Operators.TangentKernel

/-!
Deterministic two-point bounds for the finite MMNN tangent Gram kernel.  They
are direct consequences of the already-proved finite positive semidefiniteness.
-/

namespace MMNNTrain

noncomputable section

/-- A tangent-kernel cross term is at most the average of its two diagonal
values. -/
theorem tangentKernel_cross_le_average_diagonal {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (x y : ℝ) :
    tangentKernel fixed parameters x y ≤
      (tangentKernel fixed parameters x x + tangentKernel fixed parameters y y) / 2 := by
  let point : Fin 2 → ℝ := fun a => if a = 0 then x else y
  let coefficient : Fin 2 → ℝ := fun a => if a = 0 then 1 else -1
  have hquadratic := tangentKernel_quadraticForm_nonneg fixed parameters coefficient point
  have hminus : 0 ≤ tangentKernel fixed parameters x x +
      -tangentKernel fixed parameters x y +
        (-tangentKernel fixed parameters y x + tangentKernel fixed parameters y y) := by
    simpa [point, coefficient, Fin.sum_univ_two] using hquadratic
  rw [tangentKernel_comm fixed parameters y x] at hminus
  linarith

/-- The negative of a tangent-kernel cross term is bounded by the same
average diagonal value. -/
private theorem neg_tangentKernel_cross_le_average_diagonal {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (x y : ℝ) :
    -tangentKernel fixed parameters x y ≤
      (tangentKernel fixed parameters x x + tangentKernel fixed parameters y y) / 2 := by
  let point : Fin 2 → ℝ := fun a => if a = 0 then x else y
  let coefficient : Fin 2 → ℝ := fun _ => 1
  have hquadratic := tangentKernel_quadraticForm_nonneg fixed parameters coefficient point
  have hplus : 0 ≤ tangentKernel fixed parameters x x +
      tangentKernel fixed parameters x y +
        (tangentKernel fixed parameters y x + tangentKernel fixed parameters y y) := by
    simpa [point, coefficient, Fin.sum_univ_two] using hquadratic
  rw [tangentKernel_comm fixed parameters y x] at hplus
  linarith

/-- Every tangent-kernel cross value is controlled by the average of its two
diagonal energies. -/
theorem abs_tangentKernel_le_average_diagonal {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (x y : ℝ) :
    |tangentKernel fixed parameters x y| ≤
      (tangentKernel fixed parameters x x + tangentKernel fixed parameters y y) / 2 := by
  rw [abs_le]
  constructor
  · linarith [neg_tangentKernel_cross_le_average_diagonal fixed parameters x y]
  · exact tangentKernel_cross_le_average_diagonal fixed parameters x y

end

end MMNNTrain
