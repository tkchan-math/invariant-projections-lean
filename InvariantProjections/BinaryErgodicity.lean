import InvariantProjections.BinaryProduct
import InvariantProjections.TailFlips
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne

namespace InvariantProjections.BinaryProduct
open MeasureTheory ProbabilityTheory Filter TailFlips
open scoped ENNReal

/-- Every Borel union of tail classes has probability zero or one under any
independent binary product, including nonstationary products. -/
theorem tail_zero_one (p : ℕ → unitInterval) {A : Set Signs} (hA : MeasurableSet A)
    (hinv : ∀ x y : Signs, (∃ N : ℕ, ∀ i ≥ N, x i = y i) → (x ∈ A ↔ y ∈ A)) :
    signs p A = 0 ∨ signs p A = 1 := by
  let m (i : ℕ) := (inferInstance : MeasurableSpace Bool).comap (fun x : Signs => x i)
  have hind : iIndep m (signs p) := by
    apply (iIndepFun_iff_iIndep (fun _ : ℕ => inferInstanceAs (MeasurableSpace Bool))
      (fun i (x : Signs) => x i) (signs p)).mp
    exact iIndepFun_infinitePi (X := fun _ => (id : Bool → Bool)) (fun _ => measurable_id)
  apply measure_zero_or_one_of_measurableSet_limsup_atTop (s := m)
    (fun i => (measurable_pi_apply i).comap_le) hind
  rw [limsup_eq_iInf_iSup_of_nat,MeasurableSpace.measurableSet_iInf]
  intro n
  let trunc (x : Signs) (i : ℕ) := if n ≤ i then x i else false
  have ht : @Measurable Signs Signs (⨆ i, ⨆ (_ : n ≤ i), m i) inferInstance trunc := by
    letI : MeasurableSpace Signs := ⨆ i, ⨆ (_ : n ≤ i), m i
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : n ≤ i
    · simp only [trunc,ite_eq_left hi]
      exact Measurable.of_comap_le (le_iSup_of_le i (le_iSup_of_le hi le_rfl))
    · simpa only [trunc,ite_eq_right hi] using
        (measurable_const : @Measurable Signs Bool (⨆ i, ⨆ (_ : n ≤ i), m i) inferInstance (fun _ => false))
  have e : trunc ⁻¹' A = A := by
    ext x
    exact hinv (trunc x) x ⟨n,fun i hi => ite_eq_left hi⟩
  exact e ▸ ht hA

/-- Equivalently, invariance under each finite flip gives the product zero-one law. -/
theorem flip_zero_one (p : ℕ → unitInterval) {A : Set Signs} (hA : MeasurableSet A)
    (hinv : ∀ (g : group) (x : Signs), g • x ∈ A ↔ x ∈ A) :
    signs p A = 0 ∨ signs p A = 1 := by
  apply tail_zero_one p hA
  intro x y h
  obtain ⟨g,rfl⟩ := (orbit_iff_eventual x y).mpr h
  exact (hinv g x).symm

/-- The same zero-one law holds for every measurable set invariant modulo
product-null sets under each finite flip. -/
theorem ae_flip_zero_one (p : ℕ → unitInterval) {A : Set Signs} (hA : MeasurableSet A)
    (hinv : ∀ g : group, (fun x : Signs => g • x) ⁻¹' A =ᵐ[signs p] A) :
    signs p A = 0 ∨ signs p A = 1 := by
  obtain ⟨C,hC,heq,hstable⟩ := SaturatedMeasure.invariant_representative measurable_action (signs p) hA hinv
  rw [← measure_congr heq]
  apply flip_zero_one p hC
  intro g x
  exact Set.ext_iff.mp (hstable g) x

end InvariantProjections.BinaryProduct
