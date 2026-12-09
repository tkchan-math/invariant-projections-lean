import InvariantProjections.Localization
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

namespace InvariantProjections.MeasureComparison
open MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction InnerProduct

noncomputable section
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ ν : Measure X}

/-- Regard a square-integrable section for the larger measure as the same
section for the smaller one. This map respects complex scalars. -/
def restriction (h : μ ≤ ν) : Lp H 2 ν →L[ℂ] Lp H 2 μ := by
  let h' : μ ≤ (1 : ENNReal) • ν := by simpa using h
  let L := Lp.LpToLpOfMeasureLeSMul (E := H) (p := 2) (c := 1) ENNReal.one_ne_top h'
  have ae (v : Lp H 2 ν) : L v =ᵐ[μ] v := Lp.coeFn_LpToLpOfMeasureLeSMul _ _ v
  exact { toFun := L
          map_add' := L.map_add
          map_smul' := by
            intro c v
            apply Lp.ext
            filter_upwards [ae (c • v),ae v,h.absolutelyContinuous.ae_eq (Lp.coeFn_smul c v),
              Lp.coeFn_smul c (L v)] with x h₁ h₂ h₃ h₄
            change L (c • v) x = (c • L v) x
            simpa only [h₁,h₂,h₃,Pi.smul_apply] using h₄.symm
          cont := L.continuous }

theorem restriction_ae (h : μ ≤ ν) (v : Lp H 2 ν) : restriction h v =ᵐ[μ] v :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa using h : μ ≤ (1 : ENNReal) • ν) v

theorem restriction_injective (h : μ ≤ ν) (hν : ν ≪ μ) : Function.Injective (restriction (H := H) h) := by
  intro v w hv
  apply Lp.ext
  apply hν.ae_eq
  filter_upwards [restriction_ae h v,restriction_ae h w] with x h₁ h₂
  exact h₁.symm.trans ((congrArg (fun z : Lp H 2 μ => z x) hv).trans h₂)

variable [CompleteSpace H]

/-- An injective bounded map of Hilbert spaces has adjoint with dense range. -/
theorem denseRange_adjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (D : E →L[ℂ] F) (hD : Function.Injective D) : DenseRange (adjoint D) := by
  change Dense ((adjoint D).range : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← D.orthogonal_ker]
  have h0 : D.ker = ⊥ := LinearMap.ker_eq_bot.mpr hD
  simp [h0]

omit [CompleteSpace H] in
theorem restriction_cut (h : μ ≤ ν) {C : Set X} (hC : MeasurableSet C) :
    (restriction (H := H) h).comp (FieldMultiplication.cut ν hC) =
      (FieldMultiplication.cut μ hC).comp (restriction h) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [restriction_ae h (FieldMultiplication.cut ν hC v),
    h.absolutelyContinuous.ae_eq (FieldMultiplication.cut_ae ν hC v),
    FieldMultiplication.cut_ae μ hC (restriction h v),restriction_ae h v]
    with x h₁ h₂ h₃ h₄
  change restriction h (FieldMultiplication.cut ν hC v) x =
    FieldMultiplication.cut μ hC (restriction h v) x
  rw [h₁,h₂,h₃]
  by_cases hx : x ∈ C <;> simp [Set.indicator,hx,h₄]

/-- A measurable coordinate cut is selfadjoint on the direct integral. -/
theorem adjoint_cut {C : Set X} (hC : MeasurableSet C) :
    (FieldMultiplication.cut (H := H) μ hC)† = FieldMultiplication.cut μ hC := by
  symm
  apply (eq_adjoint_iff _ _).mpr
  intro v w
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [FieldMultiplication.cut_ae μ hC v,FieldMultiplication.cut_ae μ hC w] with x hv hw
  rw [hv,hw]
  by_cases hx : x ∈ C <;> simp [Set.indicator,hx]

theorem adjoint_restriction_cut (h : μ ≤ ν) {C : Set X} (hC : MeasurableSet C) :
    (adjoint (restriction (H := H) h)).comp (FieldMultiplication.cut μ hC) =
      (FieldMultiplication.cut ν hC).comp (adjoint (restriction (H := H) h)) := by
  have he := congrArg (fun L : Lp H 2 ν →L[ℂ] Lp H 2 μ => L†) (restriction_cut (H := H) h hC)
  simpa only [adjoint_comp,adjoint_cut] using he.symm

variable [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]

theorem restriction_field (h : μ ≤ ν) (F : X →ᵇ (H →L[ℂ] H)) :
    (restriction h).comp (FieldMultiplication.representation ν F) =
      (FieldMultiplication.representation μ F).comp (restriction h) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [restriction_ae h (FieldMultiplication.representation ν F v),
    h.absolutelyContinuous.ae_eq (FieldMultiplication.operator_ae ν F v),
    FieldMultiplication.operator_ae μ F (restriction h v),restriction_ae h v] with x h₁ h₂ h₃ h₄
  change restriction h (FieldMultiplication.representation ν F v) x =
    FieldMultiplication.representation μ F (restriction h v) x
  exact h₁.trans (h₂.trans (h₃.trans (congrArg (F x) h₄)).symm)

theorem adjoint_restriction_field (h : μ ≤ ν) (F : X →ᵇ (H →L[ℂ] H)) :
    (adjoint (restriction (H := H) h)).comp (FieldMultiplication.representation μ F) =
      (FieldMultiplication.representation ν F).comp (adjoint (restriction (H := H) h)) := by
  have he := congrArg (fun L : Lp H 2 ν →L[ℂ] Lp H 2 μ => L†) (restriction_field h (star F))
  simpa only [adjoint_comp,map_star,star_eq_adjoint,adjoint_adjoint] using he.symm

end
end InvariantProjections.MeasureComparison
