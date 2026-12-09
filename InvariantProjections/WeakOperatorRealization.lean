import InvariantProjections.StrongClosure
import Mathlib.Analysis.InnerProductSpace.Dual

namespace InvariantProjections
open Filter InnerProductSpace ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I : Type*} {l : Filter I} [l.NeBot]

/-- On a Hilbert space a bounded matrix-coefficient limit is represented by
an actual bounded operator. With all approximants in a given von Neumann
algebra, their weak limit belongs to that algebra. -/
theorem exists_weak_limit_in (M : VonNeumannAlgebra H) (A : I → (H →L[ℂ] H))
    (hA : ∀ i, A i ∈ M) (bound : ∀ i, ‖A i‖ ≤ 1)
    (f : H → H → ℂ) (h : ∀ x y, Tendsto (fun i => ⟪x,A i y⟫_ℂ) l (𝓝 (f x y))) :
    ∃ T ∈ M, ∀ x y, ⟪x,T y⟫_ℂ = f x y := by
  let b : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) f
      (fun x z y => tendsto_nhds_unique (h (x+z) y)
        (by simpa only [inner_add_left] using (h x y).add (h z y)))
      (fun c x y => tendsto_nhds_unique (h (c • x) y)
        (by simpa only [inner_smul_left,smul_eq_mul] using ((h x y).const_smul ((starRingEnd ℂ) c))))
      (fun x y z => tendsto_nhds_unique (h x (y+z))
        (by simpa only [map_add,inner_add_right] using (h x y).add (h x z)))
      (fun c x y => tendsto_nhds_unique (h x (c • y))
        (by simpa only [map_smul,inner_smul_right,smul_eq_mul,RingHom.id_apply] using (h x y).const_smul c))
  have hb (x y : H) : ‖b x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
    rw [one_mul]
    apply le_of_tendsto' (h x y).norm
    intro i
    have hy : ‖A i y‖ ≤ ‖y‖ := ((A i).le_opNorm y).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (bound i) (norm_nonneg y))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg x))
  let B := b.mkContinuous₂ 1 hb
  let C := continuousLinearMapOfBilin B
  have cf (x y : H) : ⟪x,C.adjoint y⟫_ℂ = f x y :=
    (adjoint_inner_right C x y).trans (continuousLinearMapOfBilin_apply B x y)
  refine ⟨C.adjoint,mem_of_weak_limit (l := l) M hA ?_,cf⟩
  intro x y
  rw [cf]
  exact h y x

end InvariantProjections
