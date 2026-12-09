import InvariantProjections.Bicommutant
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace InvariantProjections
open ContinuousLinearMap
open scoped Classical

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Operators are determined by their entries between total diagonal ranges. -/
theorem ext_of_diagonal_entries (P : I → (H →L[ℂ] H)) (self : ∀ i, star (P i) = P i)
    (total : ∀ x : H, (∀ i, P i x = 0) → x = 0) {T S : H →L[ℂ] H}
    (entries : ∀ i j, P i * T * P j = P i * S * P j) : T = S := by
  have left (j : I) : T * P j = S * P j := by
    apply ContinuousLinearMap.ext
    intro x
    apply sub_eq_zero.mp
    apply total
    intro i
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun A : H →L[ℂ] H => A x) (entries i j)
  have right (j : I) : P j * star T = P j * star S := by
    simpa only [star_mul,self] using congrArg star (left j)
  apply star_injective
  apply ContinuousLinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply total
  intro i
  rw [map_sub,sub_eq_zero]
  exact congrArg (fun A : H →L[ℂ] H => A x) (right i)

/-- A bounded operator belongs to the full algebra exactly when all its
entries, moved to one reference corner by the matrix units, belong to the
algebra. This criterion works for any size of total system. -/
theorem mem_iff_matrix_corner_entries (M : VonNeumannAlgebra H)
    (U : I → I → (H →L[ℂ] H)) (o : I) (mem : ∀ i j, U i j ∈ M)
    (starU : ∀ i j, star (U i j) = U j i)
    (prodU : ∀ i j k l, U i j * U k l = if j = k then U i l else 0)
    (total : ∀ x : H, (∀ i, U i i x = 0) → x = 0) (T : H →L[ℂ] H) :
    T ∈ M ↔ ∀ i j, U o i * T * U j o ∈ M := by
  constructor
  · exact fun h i j => M.mul_mem (M.mul_mem (mem o i) h) (mem j o)
  · intro entries
    have mult (i j k : I) : U i j * U j k = U i k := by simpa using prodU i j j k
    have blocks (i j : I) : U i i * T * U j j ∈ M := by
      have h := M.mul_mem (M.mul_mem (mem i o) (entries i j)) (mem o j)
      have eq : U i o * (U o i * T * U j o) * U o j = U i i * T * U j j := by
        calc
          _ = ((U i o * U o i) * T) * (U j o * U o j) := by simp only [mul_assoc]
          _ = _ := by rw [mult,mult]
      exact eq ▸ h
    rw [← SetLike.mem_coe,← M.centralizer_centralizer]
    intro C hC
    apply ext_of_diagonal_entries (fun i => U i i) (fun i => starU i i) total
    intro i j
    symm
    calc
      U i i * (T * C) * U j j = (U i i * T * U j j) * C := by
        simp only [mul_assoc, ← hC (U j j) (mem j j)]
      _ = C * (U i i * T * U j j) := hC _ (blocks i j)
      _ = U i i * (C * T) * U j j := by
        calc
          _ = ((C * U i i) * T) * U j j := by simp only [mul_assoc]
          _ = _ := by rw [← hC (U i i) (mem i i)]; simp only [mul_assoc]

end InvariantProjections
