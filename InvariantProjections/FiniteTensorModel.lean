import InvariantProjections.LocalLegs
import Mathlib.Analysis.InnerProductSpace.TensorProduct

namespace InvariantProjections.Tolerance
open InnerProductSpace
open scoped TensorProduct InnerProductSpace Classical
noncomputable section

variable (B : Tolerance)

abbrev BinarySpace (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)
abbrev AuxSpace (n : ℕ) := EuclideanSpace ℂ (B.Aux n)

private def splitPrefix (n : ℕ) : TailBasis.Prefix B.Letters n ≃ ((Fin n → Bool) × B.Aux n) where
  toFun w := (fun i => (w i).1,fun i => (w i).2)
  invFun p := fun i => (p.1 i,p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The finite word-basis identification with the Hilbert tensor product of
the binary prefix space and the complementary prefix space. -/
def finiteTensorModel (n : ℕ) : (B.level n).K ≃ₗᵢ[ℂ] (BinarySpace n ⊗[ℂ] B.AuxSpace n) :=
  (B.wordBasis n).equiv ((EuclideanSpace.basisFun (Fin n → Bool) ℂ).tensorProduct
    (EuclideanSpace.basisFun (B.Aux n) ℂ)) (B.splitPrefix n)

theorem finiteTensorModel_word (n : ℕ) (w : TailBasis.Prefix B.Letters n) :
    B.finiteTensorModel n (B.wordBasis n w) =
      EuclideanSpace.basisFun (Fin n → Bool) ℂ (fun i => (w i).1) ⊗ₜ[ℂ]
        EuclideanSpace.basisFun (B.Aux n) ℂ (fun i => (w i).2) := by
  rw [finiteTensorModel,OrthonormalBasis.equiv_apply_basis]
  exact OrthonormalBasis.tensorProduct_apply _ _ _ _

/-- Conjugating a word matrix unit gives the tensor of its two ordinary
matrix units, across the binary and complementary Hilbert spaces. -/
theorem finiteTensorModel_matrix_unit (n : ℕ) (u v : Fin n → Bool) (a b : B.Aux n)
    (w : TailBasis.Prefix B.Letters n) :
    let e := EuclideanSpace.basisFun (Fin n → Bool) ℂ
    let f := EuclideanSpace.basisFun (B.Aux n) ℂ
    B.finiteTensorModel n ((B.binaryUnit n u v * B.auxUnit n a b) (B.wordBasis n w)) =
      TensorProduct.mapL (rankOne ℂ (e u) (e v)) (rankOne ℂ (f a) (f b))
        (B.finiteTensorModel n (B.wordBasis n w)) := by
  intro e f
  rw [B.binary_aux_product,rankOne_apply,map_smul,B.finiteTensorModel_word,B.finiteTensorModel_word,
    TensorProduct.mapL_tmul,rankOne_apply,rankOne_apply]
  have eq : (fun i => (v i,b i)) = w ↔ v = (fun i => (w i).1) ∧ b = (fun i => (w i).2) := by
    constructor
    · intro h
      exact ⟨funext fun i => congrArg Prod.fst (congrFun h i),funext fun i => congrArg Prod.snd (congrFun h i)⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  change ⟪B.wordBasis n (fun i => (v i,b i)),B.wordBasis n w⟫_ℂ • (e u ⊗ₜ[ℂ] f a) =
    (⟪e v,e (fun i => (w i).1)⟫_ℂ • e u) ⊗ₜ[ℂ] (⟪f b,f (fun i => (w i).2)⟫_ℂ • f a)
  simp only [orthonormal_iff_ite.mp (B.wordBasis n).orthonormal,orthonormal_iff_ite.mp e.orthonormal,
    orthonormal_iff_ite.mp f.orthonormal,eq]
  by_cases hv : v = fun i => (w i).1 <;> by_cases hb : b = fun i => (w i).2 <;>
    simp [hv,hb]

/-- Conjugation by the finite tensor coordinates sends a complementary prefix
matrix unit to the identity on the binary space tensored with that matrix unit. -/
theorem finiteTensorModel_auxUnit (n : ℕ) (a b : B.Aux n) :
    let f := EuclideanSpace.basisFun (B.Aux n) ℂ
    (B.finiteTensorModel n).conjStarAlgEquiv (B.auxUnit n a b) =
      TensorProduct.mapL (ContinuousLinearMap.id ℂ (BinarySpace n)) (rankOne ℂ (f a) (f b)) := by
  intro f
  let U := B.finiteTensorModel n
  let T := TensorProduct.mapL (ContinuousLinearMap.id ℂ (BinarySpace n)) (rankOne ℂ (f a) (f b))
  have h : U.toContinuousLinearEquiv.toContinuousLinearMap.comp (B.auxUnit n a b) =
      T.comp U.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    apply (B.wordBasis n).toBasis.ext
    intro w
    change U (B.auxUnit n a b (B.wordBasis n w)) = T (U (B.wordBasis n w))
    rw [B.auxUnit_word]
    dsimp only [U,T]
    rw [B.finiteTensorModel_word,TensorProduct.mapL_tmul,rankOne_apply]
    change B.finiteTensorModel n (if (fun i => (w i).2) = b then
        B.wordBasis n (fun i => ((w i).1,a i)) else 0) =
      EuclideanSpace.basisFun (Fin n → Bool) ℂ (fun i => (w i).1) ⊗ₜ[ℂ]
        (⟪f b,f (fun i => (w i).2)⟫_ℂ • f a)
    rw [orthonormal_iff_ite.mp f.orthonormal]
    by_cases hw : (fun i => (w i).2) = b
    · simp only [ite_eq_left hw,ite_eq_left hw.symm,one_smul,B.finiteTensorModel_word]
      rfl
    · simp only [ite_eq_right hw,ite_eq_right (Ne.symm hw),zero_smul,map_zero,TensorProduct.tmul_zero]
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := U.surjective y
  change U.conjStarAlgEquiv (B.auxUnit n a b) (U x) = T (U x)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,U.symm_apply_apply]
  exact congrArg (fun g : (B.level n).K →L[ℂ] _ => g x) h

/-- Uniform bound for passing from prefix coefficients to operator limits. -/
theorem auxUnit_norm_le_one (n : ℕ) (a b : B.Aux n) : ‖B.auxUnit n a b‖ ≤ 1 := by
  let f := EuclideanSpace.basisFun (B.Aux n) ℂ
  let U := B.finiteTensorModel n
  let T := TensorProduct.mapL (ContinuousLinearMap.id ℂ (BinarySpace n)) (rankOne ℂ (f a) (f b))
  have ht : ‖T‖ ≤ 1 := by
    apply (TensorProduct.norm_mapL_le _ _).trans
    simp only [norm_rankOne,f.norm_eq_one,mul_one]
    exact ContinuousLinearMap.norm_id_le
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h : U (B.auxUnit n a b x) = T (U x) := by
    have h' := congrArg (fun g : (BinarySpace n ⊗[ℂ] B.AuxSpace n) →L[ℂ] _ => g (U x))
      (B.finiteTensorModel_auxUnit n a b)
    change U (B.auxUnit n a b (U.symm (U x))) = T (U x) at h'
    exact (congrArg (fun z => U (B.auxUnit n a b z)) (U.symm_apply_apply x).symm).trans h'
  rw [one_mul,← U.norm_map (B.auxUnit n a b x),h,← U.norm_map x]
  exact (T.le_opNorm _).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (norm_nonneg (U x)))

end
end InvariantProjections.Tolerance
