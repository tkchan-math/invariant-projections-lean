import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.LinearAlgebra.Matrix.Trace

namespace InvariantProjections.BinaryProduct
open MeasureTheory ProbabilityTheory unitInterval
open scoped NNReal ENNReal BigOperators

/-- The parameter is the probability of the negative endpoint, encoded by true. -/
noncomputable def signs (p : ℕ → I) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun j => bernoulliMeasure true false (p j)

instance (p : ℕ → I) : IsProbabilityMeasure (signs p) := by unfold signs; infer_instance

def cylinder (s : Finset ℕ) (w : ℕ → Bool) : Set (ℕ → Bool) := Set.pi s (fun i => {w i})

theorem cylinder_mass (p : ℕ → I) (s : Finset ℕ) (w : ℕ → Bool) :
    signs p (cylinder s w) = ∏ i ∈ s, if w i then (toNNReal (p i) : ℝ≥0∞)
      else (toNNReal (σ (p i)) : ℝ≥0∞) := by
  rw [signs,cylinder,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  apply Finset.prod_congr rfl
  intro i _
  cases h : w i <;> simp

noncomputable def half : I := ⟨1/2,by constructor <;> norm_num⟩

theorem fair_cylinder_mass (s : Finset ℕ) (w : ℕ → Bool) :
    signs (fun _ => half) (cylinder s w) = (2⁻¹ : ℝ≥0∞) ^ s.card := by
  have hh : (toNNReal half : ℝ≥0∞) = 2⁻¹ := by
    rw [← ENNReal.coe_inv_two]
    apply congrArg (fun u : ℝ≥0 => (u : ℝ≥0∞))
    apply NNReal.eq
    norm_num [half]
  have hsymm : σ half = half := by apply Subtype.ext; change 1 - 1/2 = (1/2 : ℝ); norm_num
  simp [cylinder_mass,hsymm,hh]

/-- For fair signs the diagonal state at a binary word of length n is the
normalized matrix trace. Each word has weight 2⁻ⁿ and a word matrix unit
contributes its diagonal entry. -/
theorem fair_diagonal_state (n : ℕ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (∑ w : Fin n → Bool, (2⁻¹ : ℂ)^n * A w w) =
      (Fintype.card (Fin n → Bool) : ℂ)⁻¹ * Matrix.trace A := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,inv_pow,Finset.mul_sum]

end InvariantProjections.BinaryProduct
