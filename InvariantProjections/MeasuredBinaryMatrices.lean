import InvariantProjections.MeasuredBinaryAlgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.SimpleRing.Matrix

namespace InvariantProjections.Tolerance
open ContinuousLinearMap IspMinimal MeasureTheory
open scoped Classical
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- The images of full finite matrices in this binary presentation are
linear combinations of its matrix units with their usual coefficients. -/
def measuredBinaryMatrix (μ : Measure (ℕ → Bool)) (n : ℕ)
    (a : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : measuredBinaryAlgebra hJ μ :=
  ∑ u, ∑ v, a u v • measuredBinaryUnit hJ μ n u v

theorem measuredBinaryUnit_mul (μ : Measure (ℕ → Bool)) (n : ℕ) (u v w z : Fin n → Bool) :
    measuredBinaryUnit hJ μ n u v * measuredBinaryUnit hJ μ n w z =
      if v = w then measuredBinaryUnit hJ μ n u z else 0 := by
  apply Subtype.ext
  change measuredLevel hJ μ n (B.binaryUnit n u v) * measuredLevel hJ μ n (B.binaryUnit n w z) = _
  rw [← map_mul, B.binaryUnit_mul]
  by_cases same : v = w <;> simp [same, measuredBinaryUnit]

theorem star_measuredBinaryUnit (μ : Measure (ℕ → Bool)) (n : ℕ) (u v : Fin n → Bool) :
    star (measuredBinaryUnit hJ μ n u v) = measuredBinaryUnit hJ μ n v u := by
  apply Subtype.ext
  change star (measuredLevel hJ μ n (B.binaryUnit n u v)) = _
  exact (map_star (measuredLevel hJ μ n) (B.binaryUnit n u v)).symm.trans
    (congrArg (measuredLevel hJ μ n) (B.star_binaryUnit n u v))

/-- The map from the full matrix algebra preserves multiplication. -/
theorem measuredBinaryMatrix_mul (μ : Measure (ℕ → Bool)) (n : ℕ)
    (a b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    measuredBinaryMatrix hJ μ n (a*b) = measuredBinaryMatrix hJ μ n a * measuredBinaryMatrix hJ μ n b := by
  let E := measuredBinaryUnit hJ μ n
  have row (u v : Fin n → Bool) :
      E u v * measuredBinaryMatrix hJ μ n b = ∑ z, b v z • E u z := by
    change E u v * (∑ w, ∑ z, b w z • E w z) = _
    rw [Finset.mul_sum, Finset.sum_eq_single v]
    · simp only [Finset.mul_sum, mul_smul_comm, E, measuredBinaryUnit_mul, ite_true]
    · intro w _ different
      simp only [Finset.mul_sum, mul_smul_comm, E, measuredBinaryUnit_mul,
        ite_eq_right different.symm, smul_zero, Finset.sum_const_zero]
    · simp
  symm
  change (∑ u, ∑ v, a u v • E u v) * measuredBinaryMatrix hJ μ n b = _
  simp only [Finset.sum_mul, smul_mul_assoc, row, Finset.smul_sum, smul_smul]
  unfold measuredBinaryMatrix
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Matrix.mul_apply, Finset.sum_smul]

theorem measuredBinaryMatrix_star (μ : Measure (ℕ → Bool)) (n : ℕ)
    (a : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    measuredBinaryMatrix hJ μ n (star a) = star (measuredBinaryMatrix hJ μ n a) := by
  let X (u v : Fin n → Bool) := measuredLevel hJ μ n (B.binaryUnit n u v)
  have adj (u v : Fin n → Bool) : star (X u v) = X v u :=
    (map_star (measuredLevel hJ μ n) (B.binaryUnit n u v)).symm.trans
      (congrArg (measuredLevel hJ μ n) (B.star_binaryUnit n u v))
  let incl := (measuredBinaryAlgebra hJ μ).subtype
  have eval (b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
      incl (measuredBinaryMatrix hJ μ n b) = ∑ u, ∑ v, b u v • X u v := by
    unfold measuredBinaryMatrix
    simp only [map_sum, map_smul]
    rfl
  apply Subtype.ext
  change incl (measuredBinaryMatrix hJ μ n (star a)) = incl (star (measuredBinaryMatrix hJ μ n a))
  rw [map_star,eval,eval]
  simp only [_root_.star_sum, StarModule.star_smul, adj]
  change (∑ u, ∑ v, star (a v u) • X u v) = ∑ v, ∑ u, star (a v u) • X u v
  exact Finset.sum_comm

private theorem zero_smul_binaryUnit (μ : Measure (ℕ → Bool)) (n : ℕ) (u v : Fin n → Bool) :
    (0 : ℂ) • measuredBinaryUnit hJ μ n u v = 0 := by
  apply Subtype.ext
  change (0 : ℂ) • measuredLevel hJ μ n (B.binaryUnit n u v) = 0
  exact _root_.zero_smul ℂ (measuredLevel hJ μ n (B.binaryUnit n u v))

private theorem measuredBinaryMatrix_one (μ : Measure (ℕ → Bool)) (n : ℕ) :
    measuredBinaryMatrix hJ μ n 1 = 1 := by
  have diag (u : Fin n → Bool) : (∑ v, (1 : Matrix _ _ ℂ) u v • measuredBinaryUnit hJ μ n u v) =
      measuredBinaryUnit hJ μ n u u := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      rw [Matrix.one_apply_ne (Ne.symm hv), zero_smul_binaryUnit]
    · simp
  unfold measuredBinaryMatrix
  simp_rw [diag]
  apply Subtype.ext
  change (measuredBinaryAlgebra hJ μ).subtype (∑ u, measuredBinaryUnit hJ μ n u u) = 1
  rw [map_sum]
  change ∑ u, measuredLevel hJ μ n (B.binaryUnit n u u) = 1
  rw [← map_sum, B.sum_binaryUnit_diag, map_one]

/-- Every binary stage acts by a unital star homomorphism. -/
def measuredBinaryMatrixHom (μ : Measure (ℕ → Bool)) (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →⋆ₐ[ℂ] measuredBinaryAlgebra hJ μ where
  toFun := measuredBinaryMatrix hJ μ n
  map_one' := measuredBinaryMatrix_one hJ μ n
  map_zero' := by simp [measuredBinaryMatrix, zero_smul_binaryUnit]
  map_add' := by intro a b; simp [measuredBinaryMatrix, add_smul, Finset.sum_add_distrib]
  map_mul' := measuredBinaryMatrix_mul hJ μ n
  map_star' := measuredBinaryMatrix_star hJ μ n
  commutes' := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have linear (a : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
        measuredBinaryMatrix hJ μ n (z • a) = z • measuredBinaryMatrix hJ μ n a := by
      simp [measuredBinaryMatrix, Finset.smul_sum, smul_smul]
    rw [linear, measuredBinaryMatrix_one]

/-- Every finite matrix stage embeds faithfully for any probability on signs. -/
theorem measuredBinaryMatrixHom_injective (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (n : ℕ) :
    Function.Injective (measuredBinaryMatrixHom hJ μ n) := by
  let S := measuredBinaryAlgebra hJ μ
  let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
  let _ : Nontrivial S := ⟨⟨0,1,by
    intro collapse
    have h : (0 : Lp H 2 μ) = Ω := congrArg (fun a : S => a.val Ω) collapse
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (((norm_zero : ‖(0 : Lp H 2 μ)‖ = 0).symm.trans
      (congrArg norm h)).trans (reference_section_norm J μ))⟩⟩
  exact (measuredBinaryMatrixHom hJ μ n).toAlgHom.toRingHom.injective

theorem measuredBinaryMatrix_single (μ : Measure (ℕ → Bool)) (n : ℕ) (u v : Fin n → Bool) :
    measuredBinaryMatrixHom hJ μ n (Matrix.single u v 1) = measuredBinaryUnit hJ μ n u v := by
  change (∑ i, ∑ j, (Matrix.single u v (1 : ℂ) i j) • measuredBinaryUnit hJ μ n i j) = _
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro j _ hj
      rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hj), zero_smul_binaryUnit]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.single_apply_of_row_ne (Ne.symm hi), zero_smul_binaryUnit]
  · simp

/-- The source of the GNS functional is the norm closure of the finite binary
matrix images. Every matrix unit occurs already in its own finite stage. -/
theorem measuredBinaryMatrixHom_dense (μ : Measure (ℕ → Bool)) :
    let S := measuredBinaryAlgebra hJ μ
    S = (⨆ n, (S.subtype.comp (measuredBinaryMatrixHom hJ μ n)).range).topologicalClosure := by
  intro S
  let F (n : ℕ) := (S.subtype.comp (measuredBinaryMatrixHom hJ μ n)).range
  apply le_antisymm
  · apply StarSubalgebra.topologicalClosure_mono
    apply StarAlgebra.adjoin_le
    rintro _ ⟨n,u,v,rfl⟩
    apply le_iSup F n
    exact ⟨Matrix.single u v 1,congrArg Subtype.val (measuredBinaryMatrix_single hJ μ n u v)⟩
  · apply StarSubalgebra.topologicalClosure_minimal
    · apply iSup_le
      rintro n _ ⟨a,rfl⟩
      exact (measuredBinaryMatrixHom hJ μ n a).property
    · exact StarSubalgebra.isClosed_topologicalClosure _

/-- The norm-closed binary stages have the standard equal-suffix inclusion
on matrix units in the same representation. -/
theorem measuredBinaryMatrixHom_inclusion (μ : Measure (ℕ → Bool)) (n : ℕ) (u v : Fin n → Bool) :
    measuredBinaryMatrixHom hJ μ n (Matrix.single u v 1) =
      measuredBinaryMatrixHom hJ μ (n+1)
        (Matrix.single (Fin.snoc u false) (Fin.snoc v false) 1 +
         Matrix.single (Fin.snoc u true) (Fin.snoc v true) 1) := by
  simp only [map_add, measuredBinaryMatrix_single]
  apply Subtype.ext
  have compat := congrArg (FieldMultiplication.representation (H := H) μ)
    ((sectionRepresentation hJ).compatible n (B.binaryUnit n u v))
  change measuredLevel hJ μ (n+1) (B.inclusion n (B.binaryUnit n u v)) =
    measuredLevel hJ μ n (B.binaryUnit n u v) at compat
  rw [B.inclusion_binaryUnit, map_add] at compat
  exact compat.symm

end
end InvariantProjections.Tolerance
