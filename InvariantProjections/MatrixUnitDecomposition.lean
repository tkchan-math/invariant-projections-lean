import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace InvariantProjections
open ContinuousLinearMap
open scoped InnerProductSpace Classical

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A complete system of matrix units splits the Hilbert space as a Hilbert
sum of copies of one diagonal range. The elementary inclusion of each copy
is the corresponding matrix unit at the distinguished column. -/
theorem exists_matrix_unit_decomposition (U : I → I → (H →L[ℂ] H)) (o : I)
    (starU : ∀ i j, star (U i j) = U j i)
    (prodU : ∀ i j k l, U i j * U k l = if j = k then U i l else 0)
    (total : ∀ x : H, (∀ i, U i i x = 0) → x = 0) :
    let Q := (U o o - 1).ker
    ∃ e : H ≃ₗᵢ[ℂ] lp (fun _ : I => Q) 2,
      ∀ i (x : Q), e.symm (lp.single 2 i x) = U i o x := by
  intro Q
  let _ : CompleteSpace Q := (U o o - 1).isClosed_ker.completeSpace_coe
  have fix (x : Q) : U o o x = x := sub_eq_zero.mp x.property
  have applyU (i j k l : I) (x : H) :
      U i j (U k l x) = if j = k then U i l x else 0 := by
    have h := congrArg (fun T : H →L[ℂ] H => T x) (prodU i j k l)
    by_cases e : j = k <;> simpa [e] using h
  have adj (i j : I) : (U i j).adjoint = U j i := starU i j
  let V (i : I) : Q →ₗᵢ[ℂ] H := {
    toLinearMap := (U i o).toLinearMap.comp Q.subtype
    norm_map' := by
      intro x
      have e : ⟪U i o x,U i o x⟫_ℂ = ⟪(x : H),x⟫_ℂ := by
        rw [← adjoint_inner_right (U i o),adj,applyU,ite_eq_left rfl,fix]
      change ‖U i o x‖ = ‖(x : H)‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      exact (@norm_sq_eq_re_inner ℂ _ _ _ _ (U i o x)).trans
        ((congrArg Complex.re e).trans (@norm_sq_eq_re_inner ℂ _ _ _ _ (x : H)).symm) }
  have orth : OrthogonalFamily ℂ (fun _ : I => Q) V := by
    intro i j h x y
    change ⟪U i o x,U j o y⟫_ℂ = 0
    rw [← adjoint_inner_right (U i o),adj,applyU,ite_eq_right h,inner_zero_right]
  let D := (⨆ i, LinearMap.range (V i).toLinearMap).topologicalClosure
  have hD : D = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    apply total
    intro i
    let y : Q := ⟨U o i x,sub_eq_zero.mpr (by simpa using applyU o o o i x)⟩
    have hv : V i y = U i i x := by
      change U i o (U o i x) = U i i x
      simpa using applyU i o o i x
    have hm : V i y ∈ D := Submodule.le_topologicalClosure _
      ((le_iSup (fun t => LinearMap.range (V t).toLinearMap) i) ⟨y,rfl⟩)
    have hp : ⟪U i i x,x⟫_ℂ = 0 := hv ▸ D.inner_right_of_mem_orthogonal hm hx
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← adjoint_inner_right (U i i),adj,applyU,ite_eq_left rfl,inner_eq_zero_symm]
    exact hp
  let decomp := IsHilbertSum.mk orth hD.ge
  exact ⟨decomp.linearIsometryEquiv,fun i x => decomp.linearIsometryEquiv_symm_apply_single x⟩

end InvariantProjections
