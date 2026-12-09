import Minimal.Slots

namespace InvariantProjections
open IspMinimal ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The concrete matrix embeddings used in the CAR inductive system preserve adjoints. -/
theorem lift_star (d : ℕ) (A : K →L[ℂ] K) : lift d (star A) = star (lift d A) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  simp only [star_eq_adjoint, adjoint_inner_right, PiLp.inner_apply, lift_apply]

/-- Amplification repeats an operator in each slot and preserves its norm. -/
theorem norm_lift_eq (d : ℕ) (A : K →L[ℂ] K) : ‖lift d A‖ = ‖A‖ := by
  apply le_antisymm (norm_lift_le A)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let w : Pw d K := sing 0 v
  calc
    ‖A v‖ = ‖(lift d A w) 0‖ := by simp [w]
    _ ≤ ‖lift d A w‖ := norm_apply_le _ _
    _ ≤ ‖lift d A‖ * ‖w‖ := le_opNorm _ _
    _ = _ := by rw [norm_sing]

/-- Unital star-algebra map between consecutive local operator algebras. -/
def amplify (d : ℕ) : (K →L[ℂ] K) →⋆ₐ[ℂ] (Pw d K →L[ℂ] Pw d K) where
  toFun := lift d
  map_one' := lift_one
  map_zero' := lift_zero
  map_add' := fun _ _ => rfl
  map_mul' := lift_mul
  commutes' := fun _ => rfl
  map_star' := lift_star d

end
end InvariantProjections
