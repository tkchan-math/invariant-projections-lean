import InvariantProjections.SaturatedMeasure
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Discrete

namespace InvariantProjections.TailFlips
open MeasureTheory
open scoped symmDiff ENNReal

abbrev Signs := ℕ → Bool

/-- Flip exactly the signs in a finite set. -/
def flip (s : Finset ℕ) (x : Signs) (n : ℕ) : Bool := if n ∈ s then !(x n) else x n

theorem flip_twice (s : Finset ℕ) (x : Signs) : flip s (flip s x) = x := by
  funext n
  by_cases h : n ∈ s <;> simp [flip,h]

def permutation (s : Finset ℕ) : Equiv.Perm Signs :=
  ⟨flip s,flip s,flip_twice s,flip_twice s⟩

theorem permutation_mul (s t : Finset ℕ) : permutation s * permutation t = permutation (s ∆ t) := by
  ext x n
  change flip s (flip t x) n = flip (s ∆ t) x n
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp [flip,Finset.mem_symmDiff,hs,ht]

def group : Subgroup (Equiv.Perm Signs) where
  carrier := Set.range permutation
  one_mem' := ⟨∅, by ext x n; change flip ∅ x n = x n; simp [flip]⟩
  mul_mem' := by rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨s ∆ t,(permutation_mul _ _).symm⟩
  inv_mem' := by rintro _ ⟨s,rfl⟩; exact ⟨s,rfl⟩

instance : Countable group := Set.countable_range permutation |>.to_subtype

theorem measurable_action (g : group) : Measurable fun x : Signs => g • x := by
  obtain ⟨s,hs⟩ := g.property
  change Measurable fun x : Signs => (g.val : Equiv.Perm Signs) x
  rw [← hs]
  apply measurable_pi_iff.mpr
  intro n
  by_cases h : n ∈ s
  · change Measurable fun x : Signs => flip s x n
    simp only [flip,ite_eq_left h]
    exact (measurable_of_countable Bool.not).comp (measurable_pi_apply n)
  · change Measurable fun x : Signs => flip s x n
    simp only [flip,ite_eq_right h]
    exact measurable_pi_apply n

/-- Eventual equality of two sign sequences is exactly the orbit relation
of this countable group of measurable finite flips. -/
theorem orbit_iff_eventual (x y : Signs) :
    (∃ g : group, g • x = y) ↔ ∃ N : ℕ, ∀ n ≥ N, x n = y n := by
  constructor
  · rintro ⟨g,hy⟩
    obtain ⟨s,hs⟩ := g.property
    change (g.val : Equiv.Perm Signs) x = y at hy
    rw [← hs] at hy
    refine ⟨s.sup id + 1,fun n hn => ?_⟩
    have h : n ∉ s := fun hm => by have := Finset.le_sup (f := id) hm; simp only [id_eq] at this; omega
    simpa only [permutation,Equiv.coe_fn_mk,flip,ite_eq_right h] using congrFun hy n
  · rintro ⟨N,hN⟩
    let s := (Finset.range N).filter fun n => x n ≠ y n
    refine ⟨⟨permutation s,⟨s,rfl⟩⟩,?_⟩
    funext n
    change flip s x n = y n
    by_cases h : x n = y n
    · simp [s,flip,h]
    · have hn : n < N := lt_of_not_ge fun hn => h (hN n hn)
      simp only [s,flip,Finset.mem_filter,Finset.mem_range,hn,h,true_and,ne_eq,not_false_eq_true,ite_true]
      cases hx : x n <;> cases hy : y n <;> simp_all

/-- For the finite-flip action the saturation extends a probability on an
embedded tail subrelation, with equivalence of the restricted measure classes. -/
theorem exists_saturation (η : Measure Signs) [IsProbabilityMeasure η] {Y : Set Signs}
    (hY : MeasurableSet Y) (hcarried : η Yᶜ = 0)
    (hpartial : ∀ t, MeasurableSet t → t ⊆ Y → η t = 0 → ∀ b : group,
      η (((fun x : Signs => b • x) ⁻¹' t) ∩ Y) = 0) :
    ∃ ν : Measure Signs, IsProbabilityMeasure ν ∧
      (∀ b : group, Measure.QuasiMeasurePreserving (fun x : Signs => b • x) ν ν) ∧
      η ≪ ν.restrict Y ∧ ν.restrict Y ≪ η := by
  obtain ⟨g,hg⟩ := exists_surjective_nat group
  let ν := SaturatedMeasure.mixture g η
  exact ⟨ν,SaturatedMeasure.probability g η measurable_action,
    SaturatedMeasure.quasiInvariant g η measurable_action hg,
    SaturatedMeasure.restricted_class g η measurable_action hg hY hcarried hpartial⟩

/-- An ergodic embedded tail subrelation yields an ergodic nonsingular law
for all flips. The restriction retains the original measure class. -/
theorem exists_ergodic_saturation (η : Measure Signs) [IsProbabilityMeasure η] {Y : Set Signs}
    (hY : MeasurableSet Y) (hcarried : η Yᶜ = 0)
    (hpartial : ∀ C, MeasurableSet C → C ⊆ Y → η C = 0 → ∀ b : group,
      η (((fun x : Signs => b • x) ⁻¹' C) ∩ Y) = 0)
    (herg : ∀ C : Set Signs, MeasurableSet C → (∀ b : group, (fun x : Signs => b • x) ⁻¹' C = C) →
      η C = 0 ∨ η Cᶜ = 0) :
    ∃ ν : Measure Signs, IsProbabilityMeasure ν ∧ η ≪ ν.restrict Y ∧ ν.restrict Y ≪ η ∧
      (∀ t : Finset ℕ, Measure.QuasiMeasurePreserving (flip t) ν ν) ∧
      ∀ C : Set Signs, MeasurableSet C → (∀ t : Finset ℕ, (flip t) ⁻¹' C =ᵐ[ν] C) →
        ν C = 0 ∨ ν Cᶜ = 0 := by
  obtain ⟨g,hg⟩ := exists_surjective_nat group
  let ν := SaturatedMeasure.mixture g η
  obtain ⟨h₁,h₂⟩ := SaturatedMeasure.restricted_class g η measurable_action hg hY hcarried hpartial
  refine ⟨ν,SaturatedMeasure.probability g η measurable_action,h₁,h₂,?_,?_⟩
  · intro t
    exact SaturatedMeasure.quasiInvariant g η measurable_action hg (⟨permutation t,⟨t,rfl⟩⟩ : group)
  · intro C hC hf
    apply SaturatedMeasure.ergodic_of_invariant_sets g η measurable_action herg hC
    intro b
    obtain ⟨t,ht⟩ := b.property
    change (fun x : Signs => (b.val : Equiv.Perm Signs) x) ⁻¹' C =ᵐ[ν] C
    rw [← ht]
    exact hf t

end InvariantProjections.TailFlips
