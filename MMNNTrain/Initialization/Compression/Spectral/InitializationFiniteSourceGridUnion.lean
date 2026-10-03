import Mathlib.MeasureTheory.Measure.Real

/-!
Finite-grid union interface for initialization tail events.  The grid points
are deterministic and the finite label type can bundle a hidden row, Taylor
order, or both.  This is only a probability union bound: it makes no claim
that the grid controls a source continuum.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

universe u v

variable {Ω : Type u} {ι : Type v}

/-- The bad event that occurs at some deterministic source-grid point and
some finite label. -/
def finiteSourceGridBadEvent [Fintype ι] (sites : Finset ℝ)
    (bad : ℝ → ι → Set Ω) : Set Ω :=
  ⋃ t ∈ sites, ⋃ q, bad t q

/-- A finite source grid costs the literal sum of the pointwise finite-label
failure probabilities.  No measurability assumption is needed for this
subadditive measure bound. -/
theorem measureReal_finiteSourceGridBadEvent_le [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (sites : Finset ℝ) (bad : ℝ → ι → Set Ω) :
    μ.real (finiteSourceGridBadEvent sites bad) ≤
      ∑ t ∈ sites, ∑ q, μ.real (bad t q) := by
  calc
    μ.real (finiteSourceGridBadEvent sites bad) =
        μ.real (⋃ t ∈ sites, ⋃ q, bad t q) := rfl
    _ ≤ ∑ t ∈ sites, μ.real (⋃ q, bad t q) :=
      measureReal_biUnion_finset_le sites (fun t => ⋃ q, bad t q)
    _ ≤ ∑ t ∈ sites, ∑ q, μ.real (bad t q) := by
      apply Finset.sum_le_sum
      intro t ht
      exact measureReal_iUnion_fintype_le (fun q : ι => bad t q)

/-- Supplied pointwise source-grid/label bounds sum to a bound for their
finite bad-event union. -/
theorem measureReal_finiteSourceGridBadEvent_le_of_site_bounds [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (sites : Finset ℝ) (bad : ℝ → ι → Set Ω)
    (bound : ℝ → ι → ℝ)
    (hbound : ∀ t ∈ sites, ∀ q, μ.real (bad t q) ≤ bound t q) :
    μ.real (finiteSourceGridBadEvent sites bad) ≤
      ∑ t ∈ sites, ∑ q, bound t q := by
  calc
    μ.real (finiteSourceGridBadEvent sites bad) ≤
        ∑ t ∈ sites, ∑ q, μ.real (bad t q) :=
      measureReal_finiteSourceGridBadEvent_le μ sites bad
    _ ≤ ∑ t ∈ sites, ∑ q, bound t q := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro q hq
      exact hbound t ht q

end

end MMNNTrain
