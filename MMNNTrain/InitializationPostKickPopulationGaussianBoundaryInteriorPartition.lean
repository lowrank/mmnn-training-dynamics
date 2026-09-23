import MMNNTrain.InitializationPostKickPopulationGaussianBoundaryLayer

/-!
# Interior complement of the population boundary layer
-/

namespace MMNNTrain

open Set

/-- Inside the physical source interval, avoiding the two endpoint layers of
depth `d` puts a point in the corresponding closed interior interval. -/
theorem mem_postKickPopulationInterior_of_mem_source_of_not_mem_boundaryLayer
    {d x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hboundary : x ∉ postKickPopulationBoundaryLayer d) :
    x ∈ Icc (-1 + d) (1 - d) := by
  unfold postKickPopulationBoundaryLayer at hboundary
  constructor
  · by_contra h
    apply hboundary
    left
    exact ⟨hx.1, le_of_not_ge h⟩
  · by_contra h
    apply hboundary
    right
    exact ⟨le_of_not_ge h, hx.2⟩

end MMNNTrain
