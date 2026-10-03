import MMNNTrain.Model.Target.TargetCenteredDiagonalParametrix

/-!
An explicit Fourier-coefficient criterion for the nondegeneracy of the
centered target coordinate.  This is finite target-space algebra only; it
does not assert a population covariance, shell, or ridge estimate.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- Centering removes exactly the zero-frequency contribution from the
target's finite Parseval energy. -/
theorem centeredTargetL2Energy_eq_positiveFrequencyEnergy
    (target : RealTrigPolynomial) :
    target.centeredTargetL2Energy =
      (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.cosine k.succ ^ 2 +
        (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.sine k ^ 2 := by
  rw [centeredTargetL2Energy_eq, target.evalL2_inner_self_eq_coefficient_sq]
  ring

/-- Any nonzero positive Fourier coefficient makes the centered target
coordinate strictly nondegenerate in normalized `L²`. -/
theorem centeredTargetL2Energy_pos_of_exists_nonzero_positiveCoefficient
    (target : RealTrigPolynomial)
    (hcoeff : ∃ k : Fin target.degree,
      target.cosine k.succ ≠ 0 ∨ target.sine k ≠ 0) :
    0 < target.centeredTargetL2Energy := by
  rcases hcoeff with ⟨k, hcos | hsin⟩
  · rw [centeredTargetL2Energy_eq_positiveFrequencyEnergy]
    apply add_pos_of_pos_of_nonneg
    · exact mul_pos (by norm_num) <|
        Finset.sum_pos' (fun i _ => sq_nonneg (target.cosine i.succ))
          ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero hcos⟩
    · exact mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => sq_nonneg (target.sine i))
  · rw [centeredTargetL2Energy_eq_positiveFrequencyEnergy]
    apply add_pos_of_nonneg_of_pos
    · exact mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => sq_nonneg (target.cosine i.succ))
    · exact mul_pos (by norm_num) <|
        Finset.sum_pos' (fun i _ => sq_nonneg (target.sine i))
          ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero hsin⟩

/-- Positive centered energy has a nonzero positive Fourier coefficient. -/
theorem exists_nonzero_positiveCoefficient_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial)
    (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ k : Fin target.degree,
      target.cosine k.succ ≠ 0 ∨ target.sine k ≠ 0 := by
  by_contra hcoeff
  push Not at hcoeff
  rw [centeredTargetL2Energy_eq_positiveFrequencyEnergy] at henergy
  simp [hcoeff] at henergy

/-- Every target splits into the constant centered-energy branch or the
positive-frequency branch.  This is the finite target-space case split used
by later probability routes; it makes no covariance or training claim. -/
theorem centeredTargetL2Energy_eq_zero_or_exists_nonzero_positiveCoefficient
    (target : RealTrigPolynomial) :
    target.centeredTargetL2Energy = 0 ∨
      ∃ k : Fin target.degree,
        target.cosine k.succ ≠ 0 ∨ target.sine k ≠ 0 := by
  by_cases henergy : target.centeredTargetL2Energy = 0
  · exact Or.inl henergy
  · right
    apply exists_nonzero_positiveCoefficient_of_centeredTargetL2Energy_pos
    exact lt_of_le_of_ne real_inner_self_nonneg (Ne.symm henergy)

/-- The preceding finite coefficient condition supplies the nonzero-energy
hypothesis used by the diagonal Gram parametrix. -/
theorem centeredTargetL2Energy_ne_zero_of_exists_nonzero_positiveCoefficient
    (target : RealTrigPolynomial)
    (hcoeff : ∃ k : Fin target.degree,
      target.cosine k.succ ≠ 0 ∨ target.sine k ≠ 0) :
    target.centeredTargetL2Energy ≠ 0 :=
  ne_of_gt (target.centeredTargetL2Energy_pos_of_exists_nonzero_positiveCoefficient hcoeff)

end RealTrigPolynomial

end

end MMNNTrain
