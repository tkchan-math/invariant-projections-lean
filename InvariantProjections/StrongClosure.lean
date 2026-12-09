import InvariantProjections.Bicommutant
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace InvariantProjections
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I : Type*} {l : Filter I} [l.NeBot]

/-- Pointwise norm limits of operators in a concrete von Neumann algebra
belong to the algebra. In particular this applies to limits of prefix matrix units. -/
theorem mem_of_strong_limit (M : VonNeumannAlgebra H) {A : I → (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (hA : ∀ i, A i ∈ M) (h : ∀ x, Tendsto (fun i => A i x) l (𝓝 (T x))) : T ∈ M := by
  rw [← SetLike.mem_coe,← M.centralizer_centralizer]
  intro C hC
  apply ContinuousLinearMap.ext
  intro x
  have same (i : I) : C (A i x) = A i (C x) :=
    congrArg (fun b : H →L[ℂ] H => b x) (hC (A i) (hA i)).symm
  have a := (C.continuous.tendsto (T x)).comp (h x)
  have b := h (C x)
  exact tendsto_nhds_unique (a.congr same) b

/-- The same membership test only requires convergence of all matrix
coefficients, allowing weak limits of local matrix units as well. -/
theorem mem_of_weak_limit (M : VonNeumannAlgebra H) {A : I → (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (hA : ∀ i, A i ∈ M)
    (h : ∀ x y : H, Tendsto (fun i => ⟪y,A i x⟫_ℂ) l (𝓝 ⟪y,T x⟫_ℂ)) : T ∈ M := by
  rw [← SetLike.mem_coe,← M.centralizer_centralizer]
  intro C hC
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have same (i : I) : ⟪C.adjoint y,A i x⟫_ℂ = ⟪y,A i (C x)⟫_ℂ := by
    rw [adjoint_inner_left]
    exact congrArg (fun b : H →L[ℂ] H => ⟪y,b x⟫_ℂ) (hC (A i) (hA i)).symm
  have lim := tendsto_nhds_unique ((h x (C.adjoint y)).congr same) (h (C x) y)
  simpa only [mul_apply_eq_comp,Function.comp_apply,adjoint_inner_left] using lim

/-- An operator that eventually commutes with a weakly convergent family
commutes with its limit. -/
theorem commute_of_weak_limit {A : I → (H →L[ℂ] H)} {T S : H →L[ℂ] H}
    (weak : ∀ x y : H, Tendsto (fun i => ⟪x,A i y⟫_ℂ) l (𝓝 ⟪x,T y⟫_ℂ))
    (eventual : ∀ᶠ i in l, Commute S (A i)) : Commute S T := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x,S (T y)⟫_ℂ = ⟪x,T (S y)⟫_ℂ
  rw [← adjoint_inner_left]
  apply tendsto_nhds_unique (weak (S.adjoint x) y)
  apply (weak x (S y)).congr'
  filter_upwards [eventual] with i hi
  rw [adjoint_inner_left]
  exact congrArg (fun F : H →L[ℂ] H => ⟪x,F y⟫_ℂ) hi.eq.symm

end InvariantProjections
