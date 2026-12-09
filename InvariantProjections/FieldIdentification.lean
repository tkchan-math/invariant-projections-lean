import InvariantProjections.Localization
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

namespace InvariantProjections.FieldMultiplication
open MeasureTheory
open scoped InnerProductSpace Classical

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [TopologicalSpace.SeparableSpace H]

/-- Equality of integrated matrix coefficients for all test vectors identifies
the action of a bounded operator fiberwise. Testing cut constant vectors
recovers its coefficients on a countable dense family. -/
theorem action_ae_of_integrated_coefficients (μ : Measure X) [IsFiniteMeasure μ]
    (T : X → H →L[ℂ] H) (U : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (integrable : ∀ x y : Lp H 2 μ, Integrable (fun s => ⟪x s,T s (y s)⟫_ℂ) μ)
    (h : ∀ x y : Lp H 2 μ, ⟪x,U y⟫_ℂ = ∫ s, ⟪x s,T s (y s)⟫_ℂ ∂μ) (y : Lp H 2 μ) :
    U y =ᵐ[μ] fun s => T s (y s) := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq H
  have coeff (w : H) : ∀ᵐ s ∂μ, ⟪w,(U y) s⟫_ℂ = ⟪w,T s (y s)⟫_ℂ := by
    let z := Lp.const 2 μ w
    have hz := Lp.coeFn_const 2 μ w
    have left : (fun s => ⟪z s,(U y) s⟫_ℂ) =ᵐ[μ] fun s => ⟪w,(U y) s⟫_ℂ := by
      filter_upwards [hz] with s hs
      exact congrArg (fun t => ⟪t,(U y) s⟫_ℂ) hs
    have right : (fun s => ⟪z s,T s (y s)⟫_ℂ) =ᵐ[μ] fun s => ⟪w,T s (y s)⟫_ℂ := by
      filter_upwards [hz] with s hs
      exact congrArg (fun t => ⟪t,T s (y s)⟫_ℂ) hs
    apply Integrable.ae_eq_of_forall_setIntegral_eq
    · exact (L2.integrable_inner (𝕜 := ℂ) z (U y)).congr left
    · exact (integrable z y).congr right
    · intro C hC _
      have id (v : X → H) :
          ∫ s, ⟪(cut μ hC z) s,v s⟫_ℂ ∂μ = ∫ s in C, ⟪w,v s⟫_ℂ ∂μ := by
        rw [← integral_indicator hC]
        apply integral_congr_ae
        filter_upwards [cut_ae μ hC z,hz] with s hs hw
        rw [hs]
        by_cases hm : s ∈ C
        · simp only [Set.indicator_of_mem hm]
          exact congrArg (fun t => ⟪t,v s⟫_ℂ) hw
        · simp [Set.indicator_of_notMem hm]
      exact (id (fun s => (U y) s)).symm.trans ((L2.inner_def _ _).symm.trans
        ((h (cut μ hC z) y).trans (id (fun s => T s (y s)))))
  filter_upwards [ae_all_iff.mpr (fun i => coeff (d i))] with s hs
  apply ext_inner_left ℂ
  exact fun w => congrFun (hd.equalizer (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const) (funext hs)) w

end InvariantProjections.FieldMultiplication
