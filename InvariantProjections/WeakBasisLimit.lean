import InvariantProjections.StrongClosure
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.UniformConvergence

namespace InvariantProjections
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I J : Type*} {l : Filter J}

omit [CompleteSpace H] in
private theorem extend_basis_convergence (u : HilbertBasis I ℂ H) (f : J → H →L[ℂ] ℂ)
    (g : H →L[ℂ] ℂ) (K : NNReal) (hK : ∀ j, ‖f j‖ ≤ K)
    (h : ∀ i, Tendsto (fun j => f j (u i)) l (𝓝 (g (u i)))) :
    ∀ x, Tendsto (fun j => f j x) l (𝓝 (g x)) := by
  let S : Submodule ℂ H :=
    { carrier := {x | Tendsto (fun j => f j x) l (𝓝 (g x))}
      zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero]; exact tendsto_const_nhds
      add_mem' := fun {x y} hx hy => by simpa only [Set.mem_ofPred_eq,map_add] using hx.add hy
      smul_mem' := fun c x hx => by simpa only [Set.mem_ofPred_eq,map_smul] using hx.const_smul c }
  have he : Equicontinuous (fun j => (f j : H → ℂ)) :=
    (LipschitzWith.uniformEquicontinuous _ K
      (fun j => (f j).lipschitzWith_of_opNorm_le (hK j))).equicontinuous
  have hc : IsClosed (S : Set H) := he.isClosed_setOfPred_tendsto g.continuous
  have span : Submodule.span ℂ (Set.range u) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  have incl := (Submodule.span ℂ (Set.range u)).topologicalClosure_minimal span hc
  rw [u.dense_span] at incl
  exact fun x => incl (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ H))

omit [CompleteSpace H] in
private theorem extend_input (u : HilbertBasis I ℂ H) {A : J → (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (hA : ∀ j, ‖A j‖ ≤ 1) (y : H)
    (h : ∀ i, Tendsto (fun j => ⟪y,A j (u i)⟫_ℂ) l (𝓝 ⟪y,T (u i)⟫_ℂ)) :
    ∀ x, Tendsto (fun j => ⟪y,A j x⟫_ℂ) l (𝓝 ⟪y,T x⟫_ℂ) := by
  let L := innerSL ℂ y
  apply extend_basis_convergence u (fun j => L.comp (A j)) (L.comp T) ‖L‖₊ _ h
  intro j
  change ‖L.comp (A j)‖ ≤ ‖L‖
  have hm := mul_le_mul_of_nonneg_left (hA j) (norm_nonneg L)
  exact (L.opNorm_comp_le (A j)).trans (by simpa only [mul_one] using hm)

/-- For uniformly contractive operators, convergence of all Hilbert basis
matrix coefficients implies convergence of every matrix coefficient. -/
theorem weak_limit_of_basis (u : HilbertBasis I ℂ H) {A : J → (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (hA : ∀ j, ‖A j‖ ≤ 1)
    (h : ∀ i k, Tendsto (fun j => ⟪u i,A j (u k)⟫_ℂ) l (𝓝 ⟪u i,T (u k)⟫_ℂ)) :
    ∀ x y, Tendsto (fun j => ⟪y,A j x⟫_ℂ) l (𝓝 ⟪y,T x⟫_ℂ) := by
  have h₁ (i : I) := extend_input u hA (u i) (h i)
  intro x y
  have hstar : ∀ j, ‖(A j).adjoint‖ ≤ 1 := fun j => (adjoint.norm_map _).le.trans (hA j)
  have e (B : H →L[ℂ] H) (z : H) : star ⟪z,B x⟫_ℂ = ⟪x,B.adjoint z⟫_ℂ := by
    rw [adjoint_inner_right]
    exact inner_conj_symm _ _
  have adjlim (i : I) : Tendsto (fun j => ⟪x,(A j).adjoint (u i)⟫_ℂ) l (𝓝 ⟪x,T.adjoint (u i)⟫_ℂ) := by
    simpa only [← e] using (h₁ i x).star
  have ha := (extend_input u hstar x adjlim y).star
  simpa only [← e,star_star] using ha

end InvariantProjections
