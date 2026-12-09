import InvariantProjections.Localization
import InvariantProjections.Transfer
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Algebra.Spectrum

namespace InvariantProjections
open MeasureTheory
open scoped BoundedContinuousFunction CStarAlgebra

theorem represented_radius_le {A C : Type*} [CStarAlgebra A] [CStarAlgebra C]
    (ρ : A →⋆ₐ[ℂ] C) (a : A) : spectralRadius ℂ (ρ a) ≤ spectralRadius ℂ a := by
  simp only [spectralRadius_eq_of_unital]
  exact iSup_le_iSup_of_subset (AlgHom.spectrum_apply_subset ρ a)

namespace FieldMultiplication
variable {X H : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For every measure, a norm-continuous quasinilpotent contraction with
transitive fibers generates the measured bicommutant of its C*-algebra.
Its invariant projections inside that algebra are precisely its central ones. -/
theorem measured_generator (μ : Measure X) (a : X →ᵇ (H →L[ℂ] H))
    (S : StarSubalgebra ℂ (X →ᵇ (H →L[ℂ] H))) (hS : StarAlgebra.elemental ℂ a = S)
    (hc : ‖a‖ ≤ 1) (hq : spectralRadius ℂ a = 0)
    (ht : ∀ x, ∀ M : Submodule ℂ H, IsClosed (M : Set H) →
      (∀ v ∈ M, a x v ∈ M) → M = ⊥ ∨ M = ⊤) :
    let T := representation μ a
    let M := bicommutant (S.map (representation μ))
    T ∈ M ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      (∀ N : VonNeumannAlgebra (Lp H 2 μ), T ∈ N → M ≤ N) ∧
      ∀ p ∈ M, IsStarProjection p →
        ((1-p)*T*p = 0 ↔ ∀ b ∈ M, Commute p b) := by
  let ρ := representation (H := H) μ
  have hgen := represented_generator a S hS ρ (map_continuous ρ)
  refine ⟨hgen.1,(NonUnitalStarAlgHom.norm_apply_le ρ a).trans hc,
    le_antisymm ((represented_radius_le ρ a).trans_eq hq) bot_le,hgen.2,?_⟩
  intro p hp hproj
  exact ⟨invariant_central μ S a ht hp hproj,
    fun hz => invariant_of_commute hproj.isIdempotentElem.eq (hz _ hgen.1)⟩

end FieldMultiplication
end InvariantProjections
