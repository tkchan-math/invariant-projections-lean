import InvariantProjections.BinaryProduct
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace InvariantProjections.BinaryProduct
open MeasureTheory
open scoped ENNReal

abbrev readPrefix (n : ℕ) (x : ℕ → Bool) : Fin n → Bool := fun i => x i.val

/-- Pushing a measure to the first n signs turns the integral of every cylinder
function into the finite sum with the actual cylinder probabilities. -/
theorem integral_prefix (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] (n : ℕ)
    (f : (Fin n → Bool) → ℂ) :
    ∫ x, f (readPrefix n x) ∂μ =
      ∑ w : Fin n → Bool, (μ (readPrefix n ⁻¹' {w})).toReal • f w := by
  have hm : Measurable (readPrefix n) := measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  have hf : Measurable f := measurable_of_countable f
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro w _
  rw [measureReal_def,Measure.map_apply hm (measurableSet_singleton w)]

/-- The exact diagonal weight of a word in a nonstationary product of binary states. -/
theorem product_prefix_mass (p : ℕ → unitInterval) (n : ℕ) (w : Fin n → Bool) :
    signs p (readPrefix n ⁻¹' {w}) = ∏ i : Fin n,
      if w i then (unitInterval.toNNReal (p i.val) : ENNReal)
      else (unitInterval.toNNReal (unitInterval.symm (p i.val)) : ENNReal) := by
  let z (i : ℕ) := if h : i < n then w ⟨i,h⟩ else false
  have e : readPrefix n ⁻¹' {w} = cylinder (Finset.range n) z := by
    ext x
    change readPrefix n x = w ↔ ∀ j ∈ Finset.range n, x j ∈ {z j}
    constructor
    · intro h j hj
      have hj' := Finset.mem_range.mp hj
      simpa [z,hj'] using congrFun h ⟨j,hj'⟩
    · intro h
      funext i
      simpa [z,i.isLt] using h i.val (Finset.mem_range.mpr i.isLt)
  rw [e,cylinder_mass,Finset.prod_fin_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  simp [z,Finset.mem_range.mp hi]

theorem fair_prefix_mass (n : ℕ) (w : Fin n → Bool) :
    signs (fun _ => half) (readPrefix n ⁻¹' {w}) = (2⁻¹ : ℝ≥0∞)^n := by
  let z (i : ℕ) := if h : i < n then w ⟨i,h⟩ else false
  have e : readPrefix n ⁻¹' {w} = cylinder (Finset.range n) z := by
    ext x
    change readPrefix n x = w ↔ ∀ j ∈ Finset.range n, x j ∈ {z j}
    constructor
    · intro h j hj
      have hj' := Finset.mem_range.mp hj
      simpa [z,hj'] using congrFun h ⟨j,hj'⟩
    · intro h
      funext i
      simpa [z,i.isLt] using h i.val (Finset.mem_range.mpr i.isLt)
  rw [e,fair_cylinder_mass,Finset.card_range]

/-- Under fair signs the finite-prefix integral is exactly the unweighted
normalized sum. It can be applied to the diagonal of any local binary matrix. -/
theorem fair_prefix_integral (n : ℕ) (f : (Fin n → Bool) → ℂ) :
    ∫ x, f (readPrefix n x) ∂signs (fun _ => half) =
      ∑ w : Fin n → Bool, ((2⁻¹ : ℝ≥0∞)^n).toReal • f w := by
  simp only [integral_prefix,fair_prefix_mass]

end InvariantProjections.BinaryProduct
