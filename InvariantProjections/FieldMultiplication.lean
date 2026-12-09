import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace InvariantProjections
open MeasureTheory
open scoped InnerProductSpace

open scoped BoundedContinuousFunction

noncomputable section
variable {X H : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure X)

namespace FieldMultiplication

omit [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompleteSpace H] in
private theorem norm_apply_le (F : X →ᵇ (H →L[ℂ] H)) (s : X) (v : H) :
    ‖F s v‖ ≤ ‖F‖ * ‖v‖ :=
  ((F s).le_opNorm v).trans (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm s) (norm_nonneg v))

omit [CompleteSpace H] in
private theorem memLp (F : X →ᵇ (H →L[ℂ] H)) (v : Lp H 2 μ) :
    MemLp (fun x => F x (v x)) 2 μ := by
  have hmeas := (ContinuousLinearMap.apply ℂ H).aestronglyMeasurable_comp₂
    (Lp.aestronglyMeasurable v) (F.continuous.aestronglyMeasurable (μ := μ))
  apply (Lp.memLp (‖F‖ • v)).of_le hmeas
  filter_upwards [Lp.coeFn_smul ‖F‖ v] with x hx
  rw [hx]
  simpa [norm_smul, abs_of_nonneg (norm_nonneg F)] using norm_apply_le F x (v x)

private def action (F : X →ᵇ (H →L[ℂ] H)) (v : Lp H 2 μ) : Lp H 2 μ :=
  (memLp μ F v).toLp _

private theorem action_ae (F : X →ᵇ (H →L[ℂ] H)) (v : Lp H 2 μ) :
    action μ F v =ᵐ[μ] fun x => F x (v x) := (memLp μ F v).coeFn_toLp

private def actionL (F : X →ᵇ (H →L[ℂ] H)) : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ where
  toFun := action μ F
  map_add' v w := by
    apply Lp.ext
    filter_upwards [action_ae μ F (v+w), Lp.coeFn_add v w,
      Lp.coeFn_add (action μ F v) (action μ F w), action_ae μ F v, action_ae μ F w]
      with x h1 h2 h3 h4 h5
    change action μ F (v+w) x = (action μ F v + action μ F w) x
    rw [h1,h2,h3]; simp only [Pi.add_apply,map_add,h4,h5]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [action_ae μ F (c • v), Lp.coeFn_smul c v,
      Lp.coeFn_smul c (action μ F v), action_ae μ F v] with x h1 h2 h3 h4
    change action μ F (c • v) x = (c • action μ F v) x
    rw [h1,h2,h3]; simp only [Pi.smul_apply,map_smul,h4]

def operator (F : X →ᵇ (H →L[ℂ] H)) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  (actionL μ F).mkContinuous ‖F‖ (by
    intro v
    have h : ‖action μ F v‖ ≤ ‖‖F‖ • v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [action_ae μ F v, Lp.coeFn_smul ‖F‖ v] with s hs hv
      rw [hs,hv]
      simpa [norm_smul, abs_of_nonneg (norm_nonneg F)] using norm_apply_le F s (v s)
    change ‖action μ F v‖ ≤ ‖F‖ * ‖v‖
    simpa [norm_smul, abs_of_nonneg (norm_nonneg F)] using h)

theorem operator_ae (F : X →ᵇ (H →L[ℂ] H)) (v : Lp H 2 μ) :
    operator μ F v =ᵐ[μ] fun x => F x (v x) := action_ae μ F v

/-- A continuous field acts on the constant Hilbert-space direct integral by
pointwise multiplication. The complex inner product identifies its adjoint. -/
def representation : (X →ᵇ (H →L[ℂ] H)) →⋆ₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ) where
  toFun := operator μ
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    exact (operator_ae μ 1 v).mono fun x h => h
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    have h : ⇑(0 : Lp H 2 μ) =ᵐ[μ] 0 := Lp.coeFn_zero H 2 μ
    exact (operator_ae μ 0 v).trans h.symm
  map_mul' F G := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [operator_ae μ (F*G) v,operator_ae μ F (operator μ G v),operator_ae μ G v]
      with x h1 h2 h3
    change operator μ (F*G) v x = operator μ F (operator μ G v) x
    rw [h1,h2,h3]; rfl
  map_add' F G := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [operator_ae μ (F+G) v, Lp.coeFn_add (operator μ F v) (operator μ G v),
      operator_ae μ F v, operator_ae μ G v] with x h1 h2 h3 h4
    change operator μ (F+G) v x = (operator μ F v + operator μ G v) x
    rw [h1,h2]; change F x (v x) + G x (v x) = _; simp only [Pi.add_apply,h3,h4]
  commutes' c := by
    apply ContinuousLinearMap.ext
    intro v
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    apply Lp.ext
    filter_upwards [operator_ae μ (c • 1) v, Lp.coeFn_smul c v] with x h1 h2
    exact h1.trans h2.symm
  map_star' F := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [operator_ae μ (star F) v,operator_ae μ F w] with x h1 h2
    rw [h1,h2]
    exact ContinuousLinearMap.adjoint_inner_left (F x) _ _

/-- On a finite measure of full support the constant sections detect the entire
continuous field. In particular, the tracial product measure loses no local matrices. -/
theorem representation_injective [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ] :
    Function.Injective (representation (H := H) μ) := by
  intro F G he
  apply BoundedContinuousFunction.ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  let u := Lp.const 2 μ v
  have hv : u =ᵐ[μ] Function.const X v := Lp.coeFn_const _ _ _
  have equal : operator μ F u = operator μ G u :=
    congrArg (fun A : Lp H 2 μ →L[ℂ] Lp H 2 μ => A u) he
  have hae : (fun y => F y v) =ᵐ[μ] fun y => G y v := by
    filter_upwards [operator_ae μ F u, operator_ae μ G u, hv] with y hF hG hy
    change u y = v at hy
    rw [equal] at hF
    exact hy ▸ (hF.symm.trans hG)
  exact congrFun (Measure.eq_of_ae_eq hae (F.continuous.clm_apply continuous_const)
    (G.continuous.clm_apply continuous_const)) x

end FieldMultiplication
end
end InvariantProjections
