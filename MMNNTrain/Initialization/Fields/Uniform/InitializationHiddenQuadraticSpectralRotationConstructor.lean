import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticGeneralGaussianTail
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeRotationInvariance

/-!
The actual-law constructor for spectral quadratic hidden-kick certificates.

The spectral data remain analytic inputs.  The rotation-invariance field is
automatic for every deterministic real linear isometry because the project's
standardized output-amplitude vector is centered isotropic Gaussian.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Build a spectral quadratic hidden-kick certificate without separately
assuming invariance of the standardized amplitude law under its diagonalizer.
That invariance follows from the actual initialization law. -/
noncomputable def hasSourceInitialHiddenQuadraticSpectralDiagonalization_of_rotation
    {n r : ℕ} (hn : n ≠ 0) (Q : Matrix (Fin n) (Fin n) ℝ)
    (diagonalizer :
      InitialAmplitudeEuclideanSpace n ≃ₗᵢ[ℝ] InitialAmplitudeEuclideanSpace n)
    (eigenvalue : Fin n → ℝ) (hposSemidef : Q.PosSemidef)
    (heigenvalue_nonneg : ∀ k, 0 ≤ eigenvalue k)
    (hdiagonalizes : ∀ xi,
      sourceInitialHiddenQuadraticMatrixForm Q xi =
        ∑ k, eigenvalue k * (diagonalizer xi) k ^ 2) :
    HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q where
  posSemidef := hposSemidef
  diagonalizer := diagonalizer
  eigenvalue := eigenvalue
  eigenvalue_nonneg := heigenvalue_nonneg
  diagonalizes := hdiagonalizes
  invariant :=
    initialization_standardizedOutputAmplitudeEuclideanVector_linearIsometry_hasLaw
      n r hn diagonalizer

end

end MMNNTrain
