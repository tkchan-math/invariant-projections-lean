import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace InvariantProjections

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Quantitative endpoint pairing used in the finite coupled-block step.
The tests are explicit, so identifying the test set for a concrete block is
a separate mathematical hypothesis. -/
def HasReach (tests : Set (H →L[ℂ] H)) (left right : H → ℝ) (μ : ℝ) : Prop :=
  ∀ v w : H, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ left v → 1 / 2 ≤ right w →
    ∃ b ∈ tests, μ ≤ (inner ℂ (b v) w).re

/-- Unitary transport preserves the Reach constant. To apply this to signed
endpoints one only needs the endpoint norms to agree after transport. -/
theorem HasReach.conjugate {tests : Set (H →L[ℂ] H)} {left right : H → ℝ} {μ : ℝ}
    (h : HasReach tests left right μ) (U : H ≃ₗᵢ[ℂ] K)
    {left' right' : K → ℝ} (hL : ∀ v, left' (U v) = left v)
    (hR : ∀ v, right' (U v) = right v) :
    HasReach (U.conjStarAlgEquiv '' tests) left' right' μ := by
  intro v w hv hw hleft hright
  obtain ⟨b, hb, hμ⟩ := h (U.symm v) (U.symm w) (by simpa using hv)
    (by simpa using hw)
    (by simpa [← hL] using hleft) (by simpa [← hR] using hright)
  refine ⟨U.conjStarAlgEquiv b, ⟨b, hb, rfl⟩, ?_⟩
  simpa [LinearIsometryEquiv.inner_map_eq_flip] using hμ

end InvariantProjections
