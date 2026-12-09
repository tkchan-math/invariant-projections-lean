import InvariantProjections.FieldMultiplication
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace InvariantProjections.FieldMultiplication
open MeasureTheory Filter
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {X H : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A pointwise weak operator limit of uniformly contractive fields has the
expected integrated matrix coefficients on the measured Hilbert space. -/
theorem integrable_and_measured_weak_coefficients (μ : Measure X) (F : ℕ → X →ᵇ (H →L[ℂ] H))
    (T : X → (H →L[ℂ] H)) (bound : ∀ n s, ‖F n s‖ ≤ 1)
    (h : ∀ s x y, Tendsto (fun n => ⟪y,F n s x⟫_ℂ) atTop (𝓝 ⟪y,T s x⟫_ℂ))
    (x y : Lp H 2 μ) :
    Integrable (fun s => ⟪y s,T s (x s)⟫_ℂ) μ ∧
    Tendsto (fun n => ⟪y,representation μ (F n) x⟫_ℂ) atTop
      (𝓝 (∫ s, ⟪y s,T s (x s)⟫_ℂ ∂μ)) := by
  let f (n : ℕ) (s : X) := ⟪y s,F n s (x s)⟫_ℂ
  have ae (n : ℕ) : (fun s => ⟪y s,(representation μ (F n) x) s⟫_ℂ) =ᵐ[μ] f n := by
    filter_upwards [operator_ae μ (F n) x] with s hs
    exact congrArg (fun v => ⟪y s,v⟫_ℂ) hs
  have e (n : ℕ) : ⟪y,representation μ (F n) x⟫_ℂ = ∫ s, f n s ∂μ :=
    (L2.inner_def _ _).trans (integral_congr_ae (ae n))
  have hm (n : ℕ) : AEStronglyMeasurable (f n) μ :=
    ((Lp.aestronglyMeasurable y).inner (Lp.aestronglyMeasurable (representation μ (F n) x))).congr (ae n)
  have hd := (Lp.memLp y).norm.integrable_mul (Lp.memLp x).norm
  have hb (n : ℕ) (s : X) : ‖f n s‖ ≤ ‖y s‖ * ‖x s‖ := by
    have le : ‖F n s (x s)‖ ≤ ‖x s‖ := ((F n s).le_opNorm _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (bound n s) (norm_nonneg (x s)))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left le (norm_nonneg _))
  have hl : ∀ᵐ s ∂μ, Tendsto (fun n => f n s) atTop (𝓝 ⟪y s,T s (x s)⟫_ℂ) :=
    Eventually.of_forall fun s => h s (x s) (y s)
  constructor
  · exact hd.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl)
      (Eventually.of_forall fun s => le_of_tendsto' (h s (x s) (y s)).norm (fun n => hb n s))
  · simp_rw [e]
    exact tendsto_integral_of_dominated_convergence _ hm hd (fun n => Eventually.of_forall (hb n)) hl

theorem measured_weak_coefficients (μ : Measure X) (F : ℕ → X →ᵇ (H →L[ℂ] H))
    (T : X → (H →L[ℂ] H)) (bound : ∀ n s, ‖F n s‖ ≤ 1)
    (h : ∀ s x y, Tendsto (fun n => ⟪y,F n s x⟫_ℂ) atTop (𝓝 ⟪y,T s x⟫_ℂ))
    (x y : Lp H 2 μ) :
    Tendsto (fun n => ⟪y,representation μ (F n) x⟫_ℂ) atTop
      (𝓝 (∫ s, ⟪y s,T s (x s)⟫_ℂ ∂μ)) :=
  (integrable_and_measured_weak_coefficients μ F T bound h x y).2

end InvariantProjections.FieldMultiplication
