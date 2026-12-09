import InvariantProjections.TailFlips
import InvariantProjections.FieldMultiplication
import InvariantProjections.Bicommutant

namespace InvariantProjections.TailFlips
open MeasureTheory
open scoped BoundedContinuousFunction

/-- Every orbit meets every nonempty open set. Hence a nonsingular probability
for the finite flips gives positive measure to every nonempty open set. -/
theorem fullSupport_of_quasiInvariant (μ : Measure Signs) [IsProbabilityMeasure μ]
    (hn : ∀ t, Measure.QuasiMeasurePreserving (flip t) μ μ) : Measure.IsOpenPosMeasure μ := by
  classical
  constructor
  rintro U hU ⟨y,hy⟩ hnull
  obtain ⟨I,V,hV,hVU⟩ := isOpen_pi_iff.mp hU y hy
  have cover : (⋃ t : Finset ℕ, flip t ⁻¹' U) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let t := I.filter (fun j => x j ≠ y j)
    apply Set.mem_iUnion.mpr
    refine ⟨t,hVU ?_⟩
    intro i hi
    have he : flip t x i = y i := by
      by_cases h : x i = y i
      · simp [flip,t,h]
      · have hm : i ∈ t := Finset.mem_filter.mpr ⟨hi,h⟩
        cases hx : x i <;> cases hy : y i <;> simp_all [flip]
    rw [he]
    exact (hV i hi).2
  have hz := measure_iUnion_null fun t : Finset ℕ => (hn t).preimage_null hnull
  rw [cover,measure_univ] at hz
  exact one_ne_zero hz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual multiplication representation is faithful on the entire
continuous field algebra for every quasi-invariant sign probability. -/
theorem faithful_sign_representation (μ : Measure Signs) [IsProbabilityMeasure μ]
    (hn : ∀ t, Measure.QuasiMeasurePreserving (flip t) μ μ) :
    Function.Injective (FieldMultiplication.representation (H := H) μ) := by
  let _ := fullSupport_of_quasiInvariant μ hn
  exact FieldMultiplication.representation_injective μ

private theorem into_bicommutant {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hinj : Function.Injective ρ) (S : StarSubalgebra ℂ A) :
    let M := bicommutant (S.map ρ)
    ∃ ι : S →⋆ₐ[ℂ] M.toStarSubalgebra, Function.Injective ι ∧ ∀ a : S, (ι a).val = ρ a.val := by
  intro M
  have incl : S.map ρ ≤ M.toStarSubalgebra := (bicommutant_le_iff (S.map ρ) M).mp (le_refl M)
  have mem (a : S) : ρ a.val ∈ M.toStarSubalgebra := incl ⟨a.val,a.property,rfl⟩
  let ι := (ρ.comp S.subtype).codRestrict M.toStarSubalgebra mem
  refine ⟨ι,?_,fun _ => rfl⟩
  intro a b h
  have e : ρ a.val = ρ b.val := congrArg (fun y : M.toStarSubalgebra => y.val) h
  exact Subtype.ext (hinj e)

set_option maxHeartbeats 1200000 in
/-- Restricting the faithful representation to a common field algebra gives
the unital embedding into its concrete von Neumann closure. -/
theorem exists_faithful_embedding (μ : Measure Signs) [IsProbabilityMeasure μ]
    (hn : ∀ t, Measure.QuasiMeasurePreserving (flip t) μ μ)
    (S : StarSubalgebra ℂ (Signs →ᵇ (H →L[ℂ] H))) :
    let ρ := FieldMultiplication.representation (H := H) μ
    let M := bicommutant (S.map ρ)
    ∃ ι : S →⋆ₐ[ℂ] M.toStarSubalgebra, Function.Injective ι ∧ ∀ a : S, (ι a).val = ρ a.val := by
  intro ρ
  exact into_bicommutant (A := Signs →ᵇ (H →L[ℂ] H)) (H := Lp H 2 μ) ρ (faithful_sign_representation (H := H) μ hn) S

end InvariantProjections.TailFlips
