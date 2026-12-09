import InvariantProjections.CyclicEquivalence
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

namespace InvariantProjections
open UniformSpace
open scoped InnerProductSpace ComplexOrder

variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The positive linear functional defined by a vector in a star representation. -/
noncomputable def vectorFunctional (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (u : H) : A →ₚ[ℂ] ℂ := by
  let L : A →ₗ[ℂ] ℂ :=
    { toFun := fun a => ⟪u,π a u⟫_ℂ
      map_add' := fun a b => by simp [inner_add_right]
      map_smul' := fun c a => by simp [inner_smul_right] }
  apply PositiveLinearMap.mk₀ L
  intro a ha
  obtain ⟨b,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  change 0 ≤ ⟪u,π (star b * b) u⟫_ℂ
  rw [map_mul,map_star,ContinuousLinearMap.star_eq_adjoint,mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  positivity

theorem vectorFunctional_apply (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (u : H) (a : A) :
    vectorFunctional π u a = ⟪u,π a u⟫_ℂ := rfl

/-- A cyclic realization of a positive functional is intertwined, on every
algebra element, by a unitary from mathlib's GNS representation. -/
theorem cyclic_equivalent_to_GNS (f : A →ₚ[ℂ] ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (u : H) (hd : DenseRange fun a => π a u) (hs : ∀ a, ⟪u,π a u⟫_ℂ = f a) :
    let e : f.GNS := (f.toPreGNS (1 : A) : f.PreGNS)
    ∃ U : f.GNS ≃ₗᵢ[ℂ] H, U e = u ∧ ∀ a x, U (f.gnsStarAlgHom a x) = π a (U x) := by
  intro e
  have he (a : A) : f.gnsStarAlgHom a e = (f.toPreGNS a : f.PreGNS) := by
    change f.gnsNonUnitalStarAlgHom a (f.toPreGNS 1 : f.PreGNS) = _
    rw [f.gnsNonUnitalStarAlgHom_apply_coe]
    change ((f.toPreGNS (a*1) : f.PreGNS) : f.GNS) = _
    rw [mul_one]
  apply cyclic_representations_equivalent _ π e u _ hd
  · intro a
    rw [he,hs]
    change ⟪((f.toPreGNS (1 : A) : f.PreGNS) : f.GNS),((f.toPreGNS a : f.PreGNS) : f.GNS)⟫_ℂ = _
    rw [Completion.inner_coe,f.preGNS_inner_def]
    simp
  · have eq : (fun a => f.gnsStarAlgHom a e) = fun a => ((f.toPreGNS a : f.PreGNS) : f.GNS) :=
      funext he
    rw [eq]
    exact Completion.denseRange_coe.comp f.toPreGNS.surjective.denseRange (Completion.continuous_coe _)

/-- Spatial realization of the GNS construction taking its distinguished vector
to the specified vector in the representation. -/
def HasVectorGNSModel (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (u : H) : Prop :=
  let f := vectorFunctional π u
  let e : f.GNS := (f.toPreGNS (1 : A) : f.PreGNS)
  ∃ U : f.GNS ≃ₗᵢ[ℂ] H, U e = u ∧ ∀ a x, U (f.gnsStarAlgHom a x) = π a (U x)

theorem hasVectorGNSModel_of_denseRange (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (u : H)
    (hd : DenseRange fun a => π a u) : HasVectorGNSModel π u :=
  cyclic_equivalent_to_GNS (vectorFunctional π u) π u hd (fun _ => rfl)

end InvariantProjections
