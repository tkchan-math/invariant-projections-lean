import InvariantProjections.MeasuredBasis
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace InvariantProjections.MeasuredBasis
open ContinuousLinearMap
open scoped InnerProductSpace Classical
noncomputable section

variable {I K : Type*}

private theorem posTwo : 0 < (2 : ENNReal).toReal := by norm_num

/-- Restrict a square-summable coefficient vector to one complementary coordinate. -/
def wordRow (k : K) : Coeff (I × K) →L[ℂ] Coeff I := by
  let f : Coeff (I × K) →ₗ[ℂ] Coeff I :=
    { toFun := fun x => ⟨fun i => x (i,k), by
        apply memℓp_gen_iff posTwo |>.mpr
        exact ((lp.memℓp x).summable posTwo).comp_injective (show Function.Injective (fun i : I => (i,k)) from fun _ _ e => congrArg Prod.fst e)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply f.mkContinuous 1
  intro x
  rw [one_mul]
  apply lp.norm_le_of_forall_sum_le posTwo (norm_nonneg x)
  intro s
  let e : I ↪ I × K := ⟨fun i => (i,k),fun _ _ h => congrArg Prod.fst h⟩
  have he := lp.sum_rpow_le_norm_rpow posTwo x (s.map e)
  rw [Finset.sum_map] at he
  change (∑ i ∈ s, ‖x (i,k)‖ ^ (2 : ENNReal).toReal) ≤ ‖x‖ ^ (2 : ENNReal).toReal
  exact he

@[simp] theorem wordRow_apply (k : K) (x : Coeff (I × K)) (i : I) : wordRow k x i = x (i,k) := rfl

theorem wordRow_single (b k : K) (i : I) (z : ℂ) :
    wordRow b (lp.single 2 (i,k) z) = if k = b then lp.single 2 i z else 0 := by
  ext j
  by_cases h : k = b
  · subst k
    by_cases hi : i = j <;> simp [lp.single_apply,hi]
  · by_cases hi : i = j <;> simp [lp.single_apply,hi,h]

/-- The complementary matrix unit is the identity on the binary coordinate. -/
def auxiliaryMatrixUnit (a b : K) : Coeff (I × K) →L[ℂ] Coeff (I × K) :=
  (wordRow (I := I) a).adjoint.comp (wordRow b)

theorem auxiliaryMatrixUnit_coefficient (a b : K) (x y : I × K) :
    ⟪(lp.single 2 x 1 : Coeff (I × K)),auxiliaryMatrixUnit a b (lp.single 2 y 1)⟫_ℂ =
      if x.1 = y.1 ∧ x.2 = a ∧ y.2 = b then 1 else 0 := by
  obtain ⟨i,k⟩ := x
  obtain ⟨j,l⟩ := y
  change ⟪_,(wordRow a).adjoint (wordRow b (lp.single 2 (j,l) 1))⟫_ℂ = _
  rw [adjoint_inner_right,wordRow_single,wordRow_single]
  by_cases ha : k = a <;> by_cases hb : l = b <;> by_cases hi : i = j <;>
    simp_all [lp.inner_single_left,lp.single_apply,eq_comm]

end
end InvariantProjections.MeasuredBasis
