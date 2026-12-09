import InvariantProjections.BinaryErgodicity
import InvariantProjections.Localization

namespace InvariantProjections.BinaryProduct
open MeasureTheory ProbabilityTheory TailFlips unitInterval

noncomputable section
abbrev fair := signs (fun _ => half)

/-- Flipping finitely many fair signs preserves the probability measure. -/
theorem fair_flip_preserving (t : Finset ℕ) : MeasurePreserving (flip t) fair fair := by
  let f (i : ℕ) (z : Bool) := if i ∈ t then !z else z
  have hm (i : ℕ) : Measurable (f i) := measurable_of_countable _
  have hsymm : σ half = half := by apply Subtype.ext; change 1 - 1/2 = (1/2 : ℝ); norm_num
  refine ⟨measurable_pi_iff.mpr (fun i => (hm i).comp (measurable_pi_apply i)),?_⟩
  let m (_ : ℕ) := bernoulliMeasure true false half
  change (Measure.infinitePi m).map (fun x i => f i (x i)) = Measure.infinitePi m
  rw [Measure.infinitePi_map_pi m hm]
  apply congrArg Measure.infinitePi
  funext i
  rw [show m i = bernoulliMeasure true false half from rfl,map_bernoulliMeasure]
  by_cases hi : i ∈ t
  · simp [m,f,hi,bernoulliMeasure_def,hsymm,add_comm]
  · simp [m,f,hi]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pullback of a section by a finite change in the fair base. -/
def pullFlip (t : Finset ℕ) : Lp H 2 fair →L[ℂ] Lp H 2 fair :=
  (Lp.compMeasurePreservingₗᵢ ℂ (flip t) (fair_flip_preserving t)).toContinuousLinearMap

theorem pullFlip_ae (t : Finset ℕ) (v : Lp H 2 fair) :
    pullFlip t v =ᵐ[fair] fun s => v (flip t s) :=
  Lp.coeFn_compMeasurePreserving _ _

/-- Commutation of a base cut with the finite-flip pullbacks forces its
indicator to be constant almost everywhere. Testing a single nonzero vector suffices. -/
theorem cut_trivial_of_pullFlips {C : Set Signs} (hC : MeasurableSet C)
    (e : H) (he : e ≠ 0)
    (hc : ∀ t, Commute (FieldMultiplication.cut (H := H) fair hC) (pullFlip t)) :
    FieldMultiplication.cut (H := H) fair hC = 0 ∨ FieldMultiplication.cut (H := H) fair hC = 1 := by
  let P := FieldMultiplication.cut (H := H) fair hC
  let E := Lp.const 2 fair e
  have hE : E =ᵐ[fair] Function.const Signs e := Lp.coeFn_const _ _ _
  have stable (t : Finset ℕ) : (flip t) ⁻¹' C =ᵐ[fair] C := by
    have hm := fair_flip_preserving t
    have cutE := FieldMultiplication.cut_ae fair hC E
    have eq : P (pullFlip t E) = pullFlip t (P E) :=
      congrArg (fun A : Lp H 2 fair →L[ℂ] Lp H 2 fair => A E) (hc t).eq
    have right := pullFlip_ae t (P E)
    rw [← eq] at right
    filter_upwards [right,FieldMultiplication.cut_ae fair hC (pullFlip t E),pullFlip_ae t E,
      hm.quasiMeasurePreserving.ae_eq_comp cutE,hm.quasiMeasurePreserving.ae_eq_comp hE] with s hr hl hf h₁ h₂
    change (flip t s ∈ C) = (s ∈ C)
    change P (pullFlip t E) s = P E (flip t s) at hr
    change P (pullFlip t E) s = _ at hl
    change P E (flip t s) = _ at h₁
    change E (flip t s) = e at h₂
    by_cases h : s ∈ C <;> by_cases k : flip t s ∈ C <;>
      simp_all [Set.indicator]
  obtain hz | hz := ae_flip_zero_one (fun _ => half) hC (fun g => by
    obtain ⟨t,ht⟩ := g.property
    change (fun x => (g.val : Equiv.Perm Signs) x) ⁻¹' C =ᵐ[fair] C
    rw [← ht]
    exact stable t)
  · left
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [FieldMultiplication.cut_ae fair hC v,Lp.coeFn_zero H 2 fair,
      (measure_eq_zero_iff_ae_notMem.mp hz)] with s hs hzero ho
    change P v s = (0 : Lp H 2 fair) s
    rw [show P v s = _ from hs,hzero]
    simp [Set.indicator,ho]
  · right
    have hc0 : fair Cᶜ = 0 := by rw [measure_compl hC (measure_ne_top _ _),hz,measure_univ,tsub_self]
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    have hmem : ∀ᵐ s ∂fair, s ∈ C := ae_iff.mpr hc0
    filter_upwards [FieldMultiplication.cut_ae fair hC v,hmem] with s hs hin
    change P v s = v s
    simpa [P,Set.indicator,hin] using hs

end
end InvariantProjections.BinaryProduct
