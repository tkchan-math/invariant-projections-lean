import InvariantProjections.FieldMultiplication
import Mathlib.MeasureTheory.Measure.Support

namespace InvariantProjections.FieldMultiplication
open MeasureTheory
open scoped BoundedContinuousFunction

variable {X H : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (μ : Measure X) [IsFiniteMeasure μ]

/-- Equality of the measured operators determines the continuous fields at
every point of the support, even for a singular measure. -/
theorem eq_on_support {F G : X →ᵇ (H →L[ℂ] H)} (h : representation μ F = representation μ G)
    {x : X} (hx : x ∈ μ.support) : F x = G x := by
  apply ContinuousLinearMap.ext
  intro v
  let u := Lp.const 2 μ v
  have hu : u =ᵐ[μ] Function.const X v := Lp.coeFn_const _ _ _
  have hfg : operator μ F u = operator μ G u :=
    congrArg (fun A : Lp H 2 μ →L[ℂ] Lp H 2 μ => A u) h
  apply Measure.support_subset_of_isClosed (t := {y | F y v = G y v})
    (isClosed_eq (F.continuous.clm_apply continuous_const) (G.continuous.clm_apply continuous_const)) _ hx
  filter_upwards [operator_ae μ F u,operator_ae μ G u,hu] with y hF hG hy
  change u y = v at hy
  rw [hfg] at hF
  exact hy ▸ hF.symm.trans hG

theorem representation_ne_zero [NeZero μ] {F : X →ᵇ (H →L[ℂ] H)}
    (hne : ∀ x, F x ≠ 0) : representation μ F ≠ 0 := by
  intro h
  obtain ⟨x,hx⟩ := Measure.nonempty_support (NeZero.ne μ)
  apply hne x
  exact eq_on_support μ (G := 0) (h.trans (map_zero (representation μ)).symm) hx

end InvariantProjections.FieldMultiplication
