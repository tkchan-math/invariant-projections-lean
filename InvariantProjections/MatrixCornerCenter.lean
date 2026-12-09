import InvariantProjections.FactorCenter
import InvariantProjections.MatrixCorner
import InvariantProjections.MatrixUnitDecomposition
import Mathlib.Analysis.Normed.Lp.lpHolder

namespace InvariantProjections
open ContinuousLinearMap
open scoped Classical
noncomputable section

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The scalars in a corner act as multiples of its own unit. -/
def HasScalarCornerCenter (M : VonNeumannAlgebra H) (Q : H →L[ℂ] H) : Prop :=
  ∀ A ∈ M, Q * A = A → A * Q = A →
    (∀ E ∈ M, Q * E = E → E * Q = E → Commute A E) → ∃ z : ℂ, A = z • Q

/-- In a factor with a complete system of matrix units the reference corner
is itself a factor. A central element of that corner extends diagonally,
on the Hilbert sum of all copies, to a central element of the factor. -/
theorem scalar_center_of_matrix_corner (M : VonNeumannAlgebra H) (factor : HasScalarCenter M)
    (U : I → I → (H →L[ℂ] H)) (o : I) (mem : ∀ i j, U i j ∈ M)
    (starU : ∀ i j, star (U i j) = U j i)
    (prodU : ∀ i j k l, U i j * U k l = if j = k then U i l else 0)
    (total : ∀ x : H, (∀ i, U i i x = 0) → x = 0) : HasScalarCornerCenter M (U o o) := by
  intro A hA left right central
  have mul (i j k : I) : U i j * U j k = U i k := by simpa using prodU i j j k
  have extEntries {X Y : H →L[ℂ] H}
      (h : ∀ i j, U o i * X * U j o = U o i * Y * U j o) : X = Y := by
    apply ext_of_diagonal_entries (fun i => U i i) (fun i => starU i i) total
    intro i j
    have eqn (T : H →L[ℂ] H) :
        U i o * (U o i * T * U j o) * U o j = U i i * T * U j j := by
      calc
        _ = (U i o * U o i) * T * (U j o * U o j) := by simp only [mul_assoc]
        _ = _ := by rw [mul,mul]
    exact (eqn X).symm.trans ((congrArg (fun y => U i o * y * U o j) (h i j)).trans (eqn Y))
  let Q := U o o
  let K := (Q-1).ker
  let _ : CompleteSpace K := (Q-1).isClosed_ker.completeSpace_coe
  let d : K →L[ℂ] K := (A.comp K.subtypeL).codRestrict K (fun x =>
    sub_eq_zero.mpr (congrArg (fun T : H →L[ℂ] H => T (x : H)) left))
  let diagonal := lp.mapCLM (E := fun _ : I => K) (F := fun _ : I => K) 2
    (fun _ => d) (norm_nonneg d) (fun _ => le_rfl)
  have single (j : I) (x : K) : diagonal (lp.single 2 j x) = lp.single 2 j (d x) := by
    apply lp.ext
    funext i
    change d (lp.single (E := fun _ : I => K) 2 j x i) = lp.single (E := fun _ : I => K) 2 j (d x) i
    by_cases h : i = j
    · subst i
      rw [lp.single_apply_self,lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h,map_zero]
  obtain ⟨e,he⟩ := exists_matrix_unit_decomposition U o starU prodU total
  let D := e.symm.conjStarAlgEquiv diagonal
  have column (j : I) (x : K) : D (U j o x) = U j o (d x) := by
    rw [← he j x,← he j (d x)]
    change e.symm (diagonal (e (e.symm _))) = _
    rw [e.apply_symm_apply,single]
  have forward (j : I) : D * U j o = U j o * A := by
    apply ContinuousLinearMap.ext
    intro x
    let y : K := ⟨Q x,sub_eq_zero.mpr (congrArg (fun T : H →L[ℂ] H => T x) (mul o o o))⟩
    have h := column j y
    change D ((U j o * Q) x) = U j o ((A * Q) x) at h
    rwa [show U j o * Q = U j o from mul j o o,right] at h
  have backward (i : I) : U o i * D = A * U o i := by
    apply extEntries
    intro l j
    have eqn : (U o i * D) * U j o = (A * U o i) * U j o := by
      rw [mul_assoc,forward,← mul_assoc,mul_assoc A,prodU]
      by_cases h : i = j <;> simp [h,left,right]
    simpa only [mul_assoc] using congrArg (fun T => U o l * T) eqn
  have hD : D ∈ M := by
    apply (mem_iff_matrix_corner_entries M U o mem starU prodU total D).mpr
    intro i j
    rw [backward]
    exact M.mul_mem (M.mul_mem hA (mem o i)) (mem j o)
  have dc (T : H →L[ℂ] H) (hT : T ∈ M) : Commute D T := by
    apply extEntries
    intro i j
    let E := U o i * T * U j o
    have lE : Q * E = E := by
      change U o o * (U o i * T * U j o) = _
      rw [← mul_assoc,← mul_assoc,mul]
    have rE : E * Q = E := by
      change (U o i * T * U j o) * U o o = _
      rw [mul_assoc (U o i * T),mul]
    have c := (central E (M.mul_mem (M.mul_mem (mem o i) hT) (mem j o)) lE rE).eq
    calc
      U o i * (D * T) * U j o = (U o i * D) * T * U j o := by simp only [mul_assoc]
      _ = A * E := by rw [backward]; simp only [E,mul_assoc]
      _ = E * A := c
      _ = U o i * (T * D) * U j o := by simp only [E,mul_assoc,forward]
  obtain ⟨z,hz⟩ := factor D hD dc
  refine ⟨z,?_⟩
  have h := forward o
  rw [hz,smul_mul_assoc,one_mul,left] at h
  exact h.symm

end
end InvariantProjections
