import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend

namespace InvariantProjections
open ContinuousLinearMap
open scoped InnerProductSpace

variable {A H K : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Two cyclic star representations with the same vector functional are
unitarily equivalent, including agreement on every algebra element. -/
theorem cyclic_representations_equivalent
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (u : H) (v : K)
    (hπ : DenseRange fun a => π a u) (hρ : DenseRange fun a => ρ a v)
    (h : ∀ a, ⟪u,π a u⟫_ℂ = ⟪v,ρ a v⟫_ℂ) :
    ∃ U : H ≃ₗᵢ[ℂ] K, U u = v ∧ ∀ a x, U (π a x) = ρ a (U x) := by
  let p : A →ₗ[ℂ] H :=
    { toFun := fun a => π a u
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  let q : A →ₗ[ℂ] K :=
    { toFun := fun a => ρ a v
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  have hn (a : A) : ‖q a‖ = ‖p a‖ := by
    have ht := h (star a * a)
    simp only [map_mul,map_star,star_eq_adjoint,mul_apply_eq_comp,
      adjoint_inner_right] at ht
    change ‖ρ a v‖ = ‖π a u‖
    have hr : ‖π a u‖ ^ 2 = ‖ρ a v‖ ^ 2 :=
      (@norm_sq_eq_re_inner ℂ _ _ _ _ (π a u)).trans ((congrArg Complex.re ht).trans
        (@norm_sq_eq_re_inner ℂ _ _ _ _ (ρ a v)).symm)
    nlinarith [norm_nonneg (ρ a v),norm_nonneg (π a u)]
  let U := (LinearEquiv.refl ℂ A).extendOfIsometry p q hπ hρ hn
  have Ue (a : A) : U (π a u) = ρ a v :=
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ a
  refine ⟨U,by simpa using Ue 1,?_⟩
  intro a x
  have hc : IsClosed {z : H | U (π a z) = ρ a (U z)} :=
    isClosed_eq (U.continuous.comp (π a).continuous) ((ρ a).continuous.comp U.continuous)
  refine hπ.induction_on (p := fun z => U (π a z) = ρ a (U z)) x hc ?_
  intro b
  calc
    U (π a (π b u)) = U (π (a*b) u) := by rw [map_mul]; rfl
    _ = ρ (a*b) v := Ue _
    _ = ρ a (U (π b u)) := by rw [Ue,map_mul]; rfl

end InvariantProjections
