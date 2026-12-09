import InvariantProjections.MeasuredBasis
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

namespace InvariantProjections.BinaryProduct
open MeasureTheory MeasuredBasis
open scoped InnerProductSpace Classical

noncomputable section
abbrev binaryCylinders := measurableCylinders (fun _ : ℕ => Bool)

/-- A vector density on binary sign space is determined by its integrals on
finite cylinders, for every finite sign measure. -/
theorem zero_of_cylinder_integrals {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure (ℕ → Bool)} {v : (ℕ → Bool) → E} (hi : Integrable v μ)
    (h : ∀ C ∈ binaryCylinders, ∫ x in C, v x ∂μ = 0) : v =ᵐ[μ] 0 := by
  have eq (C : Set (ℕ → Bool)) (hC : C ∈ binaryCylinders) :
      μ.withDensityᵥ v C = (0 : VectorMeasure (ℕ → Bool) E) C := by
    rw [withDensityᵥ_apply hi (MeasurableSet.of_mem_measurableCylinders hC)]
    exact h C hC
  apply hi.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _)
  rw [withDensityᵥ_zero]
  exact VectorMeasure.ext_of_generateFrom binaryCylinders eq generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (eq Set.univ (univ_mem_measurableCylinders _))

/-- Cylinder indicators times single coordinate vectors are total in the
coordinate Hilbert space. The binary leg uses finite sets of flips as its index. -/
theorem cylinder_vectors_total {I : Type*} [DecidableEq I] (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ]
    (K : Submodule ℂ (Lp (Coeff I) 2 μ))
    (hk : ∀ (C : Set (ℕ → Bool)) (hC : C ∈ binaryCylinders) (i : I),
      indicatorConstLp 2 (MeasurableSet.of_mem_measurableCylinders hC) (measure_ne_top μ C)
        (lp.single 2 i (1 : ℂ) : Coeff I) ∈ K) : K.topologicalClosure = ⊤ := by
  suffices hz : Kᗮ = ⊥ by rw [← Submodule.orthogonal_orthogonal_eq_closure,hz,Submodule.bot_orthogonal_eq_top]
  apply le_antisymm _ bot_le
  intro v hv
  change v = 0
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply zero_of_cylinder_integrals ((Lp.memLp v).integrable (by norm_num))
  intro C hC
  have hh := MeasurableSet.of_mem_measurableCylinders hC
  apply lp.ext
  funext i
  have h := (K.mem_orthogonal v).mp hv _ (hk C hC i)
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral] at h
  simpa [lp.inner_single_left] using h

end
end InvariantProjections.BinaryProduct
