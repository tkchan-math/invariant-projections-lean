import InvariantProjections.HilbertSumAmplification
import InvariantProjections.SpatialTransport

namespace InvariantProjections
open ContinuousLinearMap
open scoped Classical InnerProductSpace
noncomputable section

variable {I K F : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Change the Hilbert space in each summand by the same unitary. -/
def hilbertSumUnitary (I : Type*) (u : K ≃ₗᵢ[ℂ] F) :
    lp (fun _ : I => K) 2 ≃ₗᵢ[ℂ] lp (fun _ : I => F) 2 := by
  let a := u.toLinearIsometry.toContinuousLinearMap
  let b := u.symm.toLinearIsometry.toContinuousLinearMap
  let f := lp.mapCLM 2 (fun _ : I => a) (norm_nonneg a) (fun _ => le_rfl)
  let g := lp.mapCLM 2 (fun _ : I => b) (norm_nonneg b) (fun _ => le_rfl)
  let e : lp (fun _ : I => K) 2 ≃ₗ[ℂ] lp (fun _ : I => F) 2 := {
    f.toLinearMap with
    invFun := g
    left_inv := fun x => lp.ext (funext fun i => u.symm_apply_apply (x i))
    right_inv := fun x => lp.ext (funext fun i => u.apply_symm_apply (x i)) }
  apply e.isometryOfInner
  intro x y
  apply (lp.hasSum_inner (𝕜 := ℂ) (e x) (e y)).unique
  simpa only [show ∀ i, ⟪e x i, e y i⟫_ℂ = ⟪x i, y i⟫_ℂ from
    fun i => u.inner_map_map (x i) (y i)] using lp.hasSum_inner (𝕜 := ℂ) x y

omit [CompleteSpace K] [CompleteSpace F] in
private theorem hilbertSumUnitary_symm_single (u : K ≃ₗᵢ[ℂ] F) (j : I) (x : F) :
    (hilbertSumUnitary I u).symm (lp.single 2 j x) = lp.single 2 j (u.symm x) := by
  apply lp.ext
  funext i
  change u.symm (lp.single (E := fun _ : I => F) 2 j x i) = lp.single (E := fun _ : I => K) 2 j (u.symm x) i
  by_cases h : i = j
  · subst i
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

theorem hilbertEntry_conj (u : K ≃ₗᵢ[ℂ] F) (i j : I)
    (T : lp (fun _ : I => K) 2 →L[ℂ] lp (fun _ : I => K) 2) :
    hilbertEntry i j ((hilbertSumUnitary I u).conjStarAlgEquiv T) =
      u.conjStarAlgEquiv (hilbertEntry i j T) := by
  apply ContinuousLinearMap.ext
  intro x
  change u (T ((hilbertSumUnitary I u).symm (lp.single 2 j x)) i) =
    u (T (lp.single 2 j (u.symm x)) i)
  rw [hilbertSumUnitary_symm_single]

/-- Unitary equivalence of the coefficient algebras induces unitary
equivalence of the whole spatial amplifications. -/
theorem spatialAmplification_congr (I : Type*) [Nonempty I]
    (u : K ≃ₗᵢ[ℂ] F) (N : VonNeumannAlgebra K) (A : VonNeumannAlgebra F)
    (h : N = pullVonNeumann u.conjStarAlgEquiv A) :
    spatialAmplification I N =
      pullVonNeumann (hilbertSumUnitary I u).conjStarAlgEquiv (spatialAmplification I A) := by
  apply SetLike.ext
  intro T
  rw [mem_pullVonNeumann, mem_spatialAmplification_iff, mem_spatialAmplification_iff]
  exact forall_congr' fun i => forall_congr' fun j => by rw [h, mem_pullVonNeumann, hilbertEntry_conj]

end
end InvariantProjections
