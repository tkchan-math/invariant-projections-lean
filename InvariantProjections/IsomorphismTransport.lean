import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Topology.Continuous

namespace InvariantProjections

/-- The image of a projection solves the one-sided invariance equation exactly when
the original projection does, under a unital star-algebra isomorphism. -/
theorem invariant_projection_equiv {A B : Type*} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃⋆ₐ[ℂ] B) (a p : A) :
    (IsStarProjection (e p) ∧ (1 - e p) * e a * e p = 0) ↔
    (IsStarProjection p ∧ (1 - p) * a * p = 0) := by
  have eq : e ((1 - p) * a * p) = (1 - e p) * e a * e p := by simp
  rw [← eq, map_eq_zero_iff e e.injective]
  constructor
  · rintro ⟨hp, hinv⟩
    exact ⟨by simpa using hp.map e.symm, hinv⟩
  · rintro ⟨hp, hinv⟩
    exact ⟨hp.map e, hinv⟩

/-- Triviality of the relative invariant projection lattice transfers to the
target factor, including projections specified first in the target. -/
theorem trivial_invariant_projections_of_equiv {A B : Type*} [Ring A] [Ring B]
    [StarRing A] [StarRing B] [Algebra ℂ A] [Algebra ℂ B] (e : A ≃⋆ₐ[ℂ] B) (a : A)
    (h : ∀ p : A, IsStarProjection p → (1 - p) * a * p = 0 → p = 0 ∨ p = 1) :
    ∀ p : B, IsStarProjection p → (1 - p) * e a * p = 0 → p = 0 ∨ p = 1 := by
  intro q
  obtain ⟨p, rfl⟩ := e.surjective q
  intro hp heq
  obtain ⟨proj, inv⟩ := (invariant_projection_equiv e a p).mp ⟨hp, heq⟩
  rcases h p proj inv with rfl | rfl <;> simp

/-- All power norms, and hence their root asymptotics, are preserved. -/
theorem generator_power_norm_equiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (a : A) (n : ℕ) : ‖e a ^ n‖ = ‖a ^ n‖ := by
  rw [← map_pow, StarAlgEquiv.norm_map]

/-- Density of the unital star-polynomials transfers under a continuous star
isomorphism. With the ultraweak topologies this is the generation step for
a normal factor isomorphism. No continuity of the inverse is needed here. -/
theorem dense_star_generator_of_equiv {A B : Type*} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B] [StarModule ℂ A] [StarModule ℂ B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃⋆ₐ[ℂ] B) (he : Continuous e) (a : A)
    (h : Dense ((StarAlgebra.adjoin ℂ ({a} : Set A)) : Set A)) :
    Dense ((StarAlgebra.adjoin ℂ ({e a} : Set B)) : Set B) := by
  have maps := StarAlgHom.map_adjoin e.toStarAlgHom ({a} : Set A)
  rw [Set.image_singleton] at maps
  change (StarAlgebra.adjoin ℂ ({a} : Set A)).map e.toStarAlgHom =
    StarAlgebra.adjoin ℂ ({e a} : Set B) at maps
  rw [← maps]
  exact e.surjective.denseRange.dense_image he h

end InvariantProjections
