import InvariantProjections.MatrixCorner
import InvariantProjections.MatrixUnitDecomposition
import Mathlib.Basic.Denumerable

namespace InvariantProjections
open ContinuousLinearMap
open scoped InnerProductSpace Classical

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exists_coordinate_shift (index : I ≃ ℕ) (Q : Type*) [NormedAddCommGroup Q]
    [InnerProductSpace ℂ Q] [CompleteSpace Q] :
    ∃ shift : lp (fun _ : I => Q) 2 →ₗᵢ[ℂ] lp (fun _ : I => Q) 2,
      ∀ i (x : Q), shift (lp.single 2 i x) = lp.single 2 (index.symm (index i + 1)) x := by
  classical
  let next (i : I) := index.symm (index i + 1)
  have inj : Function.Injective next := fun i j h =>
    index.injective (Nat.add_right_cancel (index.symm.injective h))
  let put (i : I) : Q →ₗᵢ[ℂ] lp (fun _ : I => Q) 2 :=
    { lp.lsingle (𝕜 := ℂ) (E := fun _ : I => Q) 2 (next i) with
      norm_map' := fun x => lp.norm_single (E := fun _ : I => Q) (p := 2) (by norm_num) (next i) x }
  have orth : OrthogonalFamily ℂ (fun _ : I => Q) put := by
    intro i j hij x y
    change ⟪lp.single (E := fun _ : I => Q) 2 (next i) x,
      lp.single (E := fun _ : I => Q) 2 (next j) y⟫_ℂ = 0
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ (inj.ne hij), inner_zero_right]
  exact ⟨orth.linearIsometry, fun i x => orth.linearIsometry_apply_single x⟩

set_option maxHeartbeats 1500000 in
/-- A total countably infinite system of matrix units gives an isometry in the
algebra whose range misses a whole nonzero diagonal summand. -/
theorem exists_proper_isometry_of_matrix_units [Countable I] [Infinite I] [Nontrivial H]
    (M : VonNeumannAlgebra H) (U : I → I → (H →L[ℂ] H)) (o : I)
    (mem : ∀ i j, U i j ∈ M) (starU : ∀ i j, star (U i j) = U j i)
    (prodU : ∀ i j k l, U i j * U k l = if j = k then U i l else 0)
    (total : ∀ x : H, (∀ i, U i i x = 0) → x = 0) :
    ∃ V ∈ M, star V * V = 1 ∧ V * star V ≠ 1 := by
  classical
  let Q := (U o o - 1).ker
  let _ : CompleteSpace Q := (U o o - 1).isClosed_ker.completeSpace_coe
  obtain ⟨e, he⟩ := exists_matrix_unit_decomposition U o starU prodU total
  let index : I ≃ ℕ := Classical.choice inferInstance
  let next (i : I) := index.symm (index i + 1)
  let first := index.symm 0
  have missing (i : I) : first ≠ next i := fun h => Nat.noConfusion (index.symm.injective h)
  obtain ⟨shift, hshift⟩ := exists_coordinate_shift index Q
  let V := e.symm.toLinearIsometry.comp (shift.comp e.toLinearIsometry)
  have column (j : I) (x : Q) : V (U j o x) = U (next j) o x := by
    rw [← he j x, ← he (next j) x]
    change e.symm (shift (e (e.symm _))) = _
    rw [e.apply_symm_apply]
    exact congrArg e.symm (hshift j x)
  have applyU (i j k l : I) (x : H) :
      U i j (U k l x) = if j = k then U i l x else 0 := by
    have h := congrArg (fun T : H →L[ℂ] H => T x) (prodU i j k l)
    by_cases h' : j = k <;> simpa [h'] using h
  have shifted (j : I) (x : H) : V (U j j x) = U (next j) j x := by
    let y : Q := ⟨U o j x, sub_eq_zero.mpr (by simpa using applyU o o o j x)⟩
    have hc := column j y
    change V (U j o (U o j x)) = U (next j) o (U o j x) at hc
    simpa only [applyU, ite_true] using hc
  have sides (i j : I) : U i i * V.toContinuousLinearMap * U j j =
      if i = next j then U i j else 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change U i i (V (U j j x)) = _
    rw [shifted, applyU]
    by_cases h : i = next j <;> simp [h]
  have hmem : V.toContinuousLinearMap ∈ M := by
    apply (mem_iff_matrix_corner_entries M U o mem starU prodU total _).mpr
    intro i j
    have eqn : U o i * V.toContinuousLinearMap * U j o =
        U o i * (U i i * V.toContinuousLinearMap * U j j) * U j o := by
      calc
        _ = ((U o i * U i i) * V.toContinuousLinearMap) * (U j j * U j o) := by
          simp only [prodU, ite_true]
        _ = _ := by simp only [mul_assoc]
    rw [eqn, sides]
    by_cases h : i = next j
    · rw [ite_eq_left h]
      exact M.mul_mem (M.mul_mem (mem o i) (mem i j)) (mem j o)
    · simp only [ite_eq_right h, mul_zero, zero_mul]
      exact M.zero_mem
  refine ⟨V.toContinuousLinearMap, hmem, V.adjoint_comp_self, ?_⟩
  intro unitary
  have annihilates : U first first * V.toContinuousLinearMap = 0 := by
    apply ext_of_diagonal_entries (fun i => U i i) (fun i => starU i i) total
    intro i j
    have hzero : U first first * V.toContinuousLinearMap * U j j = 0 := by
      rw [sides, ite_eq_right (missing j)]
    simpa only [mul_zero, zero_mul, mul_assoc] using congrArg (fun A => U i i * A) hzero
  have hfirst : U first first = 0 := by
    calc
      _ = U first first * (V.toContinuousLinearMap * star V.toContinuousLinearMap) := by rw [unitary,mul_one]
      _ = 0 := by rw [← mul_assoc, annihilates, zero_mul]
  have empty (i : I) : U i i = 0 := by
    have mul (i j k : I) : U i j * U j k = U i k := by simpa using prodU i j j k
    calc
      _ = (U i first * U first first) * U first i := by rw [mul,mul]
      _ = 0 := by rw [hfirst,mul_zero,zero_mul]
  obtain ⟨x,hx⟩ := exists_ne (0 : H)
  exact hx (total x (by simp [empty]))

end InvariantProjections
