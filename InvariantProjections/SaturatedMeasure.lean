import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic

namespace InvariantProjections
open MeasureTheory
open scoped ENNReal

namespace SaturatedMeasure
variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    (g : ℕ → G) (η : Measure X)

/-- A probability representative for the measure class on the saturation of
an embedded relation. Repetitions in the group enumeration are allowed. -/
noncomputable def mixture : Measure X :=
  Measure.sum fun j => ((2⁻¹ : ℝ≥0∞) ^ (j+1)) • Measure.map (fun x : X => g j • x) η

variable (hmeas : ∀ b : G, Measurable fun x : X => b • x)

include hmeas in
theorem probability [IsProbabilityMeasure η] : IsProbabilityMeasure (mixture g η) where
  measure_univ := by
    rw [mixture, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hmeas _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

include hmeas in
theorem null_iff (hg : Function.Surjective g) {s : Set X} (hs : MeasurableSet s) :
    mixture g η s = 0 ↔ ∀ b : G, η ((fun x : X => b • x) ⁻¹' s) = 0 := by
  rw [mixture, Measure.sum_apply_eq_zero]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hmeas _) hs, mul_eq_zero]
  constructor
  · intro h b
    obtain ⟨j,rfl⟩ := hg b
    exact (h j).resolve_left (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  · intro h j
    exact Or.inr (h _)

include hmeas in
theorem quasiInvariant (hg : Function.Surjective g) (b : G) :
    Measure.QuasiMeasurePreserving (fun x : X => b • x) (mixture g η) (mixture g η) := by
  refine ⟨hmeas b, Measure.AbsolutelyContinuous.mk fun s hs hz => ?_⟩
  rw [Measure.map_apply (hmeas b) hs, null_iff g η hmeas hg (hs.preimage (hmeas b))]
  intro c
  simpa only [Set.preimage_preimage,Function.comp_def,mul_smul] using (null_iff g η hmeas hg hs).mp hz (b*c)

include hmeas in
theorem restricted_class (hg : Function.Surjective g) {Y : Set X} (hY : MeasurableSet Y)
    (hcarried : η Yᶜ = 0)
    (hpartial : ∀ s, MeasurableSet s → s ⊆ Y → η s = 0 →
      ∀ b : G, η (((fun x : X => b • x) ⁻¹' s) ∩ Y) = 0) :
    η ≪ (mixture g η).restrict Y ∧ (mixture g η).restrict Y ≪ η := by
  constructor
  · apply Measure.AbsolutelyContinuous.mk
    intro s hs hz
    rw [Measure.restrict_apply hs] at hz
    have h1 := (null_iff g η hmeas hg (hs.inter hY)).mp hz 1
    simpa only [one_smul, Set.preimage_id', measure_inter_conull hcarried] using h1
  · apply Measure.AbsolutelyContinuous.mk
    intro s hs hz
    rw [Measure.restrict_apply hs, null_iff g η hmeas hg (hs.inter hY)]
    intro b
    rw [← measure_inter_conull (s := (fun x : X => b • x) ⁻¹' (s ∩ Y)) hcarried]
    exact hpartial _ (hs.inter hY) Set.inter_subset_right (measure_mono_null Set.inter_subset_left hz) b

include hmeas in
theorem on_invariant_set {s : Set X} (hs : MeasurableSet s)
    (hinv : ∀ b : G, (fun x : X => b • x) ⁻¹' s = s) :
    mixture g η s = η s := by
  rw [mixture, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hmeas _) hs, hinv]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

include hmeas

/-- Every measurable set invariant modulo null sets has a genuinely invariant
measurable representative by intersecting its pullbacks by the countably many translates. -/
theorem invariant_representative [Countable G] (μ : Measure X) {s : Set X} (hs : MeasurableSet s)
    (hinv : ∀ b : G, (fun x : X => b • x) ⁻¹' s =ᵐ[μ] s) :
    ∃ t : Set X, MeasurableSet t ∧ t =ᵐ[μ] s ∧ ∀ b : G, (fun x : X => b • x) ⁻¹' t = t := by
  let t := ⋂ b : G, (fun x : X => b • x) ⁻¹' s
  refine ⟨t,MeasurableSet.iInter (fun b => hs.preimage (hmeas b)),?_,?_⟩
  · simpa only [Set.iInter_const] using Filter.EventuallyEqSet.countable_iInter hinv
  · intro b
    ext x
    change b • x ∈ (⋂ c : G, (fun y : X => c • y) ⁻¹' s) ↔ x ∈ (⋂ c : G, (fun y : X => c • y) ⁻¹' s)
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h c => by simpa [← mul_smul] using h (c * b⁻¹), fun h c => by simpa [mul_smul] using h (c*b)⟩

/-- Ergodicity for the restricted relation, tested on genuinely invariant sets
of the ambient action, gives the zero-one law for all invariant-mod-null sets
of the saturated measure. -/
theorem ergodic_of_invariant_sets [Countable G]
    (hzeroOne : ∀ s : Set X, MeasurableSet s → (∀ b : G, (fun x : X => b • x) ⁻¹' s = s) →
      η s = 0 ∨ η sᶜ = 0) {s : Set X} (hs : MeasurableSet s)
    (hinv : ∀ b : G, (fun x : X => b • x) ⁻¹' s =ᵐ[mixture g η] s) :
    mixture g η s = 0 ∨ mixture g η sᶜ = 0 := by
  obtain ⟨t,ht,heq,hstable⟩ := invariant_representative hmeas (mixture g η) hs hinv
  rcases hzeroOne t ht hstable with h | h
  · left
    exact (measure_congr heq).symm.trans ((on_invariant_set g η hmeas ht hstable).trans h)
  · right
    have hcomp (b : G) : (fun x : X => b • x) ⁻¹' tᶜ = tᶜ := by rw [Set.preimage_compl,hstable]
    exact (measure_congr heq.compl).symm.trans ((on_invariant_set g η hmeas ht.compl hcomp).trans h)

end SaturatedMeasure
end InvariantProjections
