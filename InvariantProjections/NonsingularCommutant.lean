import InvariantProjections.MeasureComparison
import InvariantProjections.FlipIntertwiner

namespace InvariantProjections.Tolerance
open IspMinimal MeasureTheory ContinuousLinearMap MeasureComparison TailFlips
open scoped BoundedContinuousFunction InnerProduct CStarAlgebra

noncomputable section
variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)
  {ν : Measure Signs} (t : Finset ℕ) (hv : MeasurePreserving (flip t) ν ν)

include hv in
private def preservedPull : Lp H 2 ν →L[ℂ] Lp H 2 ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ (flip t) hv).toContinuousLinearMap

omit [CompleteSpace H] in
private theorem preservedPull_ae (v : Lp H 2 ν) :
    preservedPull t hv v =ᵐ[ν] fun s => v (flip t s) := Lp.coeFn_compMeasurePreserving _ _

private def compensated : Lp H 2 ν →L[ℂ] Lp H 2 ν :=
  (implementingFlip hJ t).compLpL 2 ν * preservedPull t hv

private theorem compensated_ae (v : Lp H 2 ν) :
    compensated hJ t hv v =ᵐ[ν] fun s => implementingFlip hJ t (v (TailFlips.flip t s)) := by
  filter_upwards [(implementingFlip hJ t).coeFn_compLpL (p := 2) (μ := ν) (preservedPull t hv v),preservedPull_ae t hv v]
    with s h k
  exact h.trans (congrArg (implementingFlip hJ t) k)

private theorem compensated_local (n : ℕ) (A : B.Mat n) :
    Commute (compensated hJ t hv) (FieldMultiplication.representation ν (sectionHom hJ n A)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  let F := sectionHom hJ n A
  let R := FieldMultiplication.representation ν F
  filter_upwards [compensated_ae hJ t hv (R v),FieldMultiplication.operator_ae ν F (compensated hJ t hv v),
    (hv).quasiMeasurePreserving.ae_eq_comp (FieldMultiplication.operator_ae ν F v),
    compensated_ae hJ t hv v] with s h₁ h₂ h₃ h₄
  change compensated hJ t hv (R v) s = R (compensated hJ t hv v) s
  change R (compensated hJ t hv v) s = _ at h₂
  change R v (TailFlips.flip t s) = F (TailFlips.flip t s) (v (TailFlips.flip t s)) at h₃
  rw [h₁,h₂,h₃,h₄]
  have hi := implementingFlip_intertwines hJ t (TailFlips.flip t s) n A
  rw [TailFlips.flip_twice] at hi
  exact congrArg (fun L : H →L[ℂ] H => L (v (TailFlips.flip t s))) hi

private theorem compensated_field {F} (hF : F ∈ (sectionRepresentation hJ).localClosure) :
    Commute (compensated hJ t hv) (FieldMultiplication.representation ν F) := by
  let π := sectionRepresentation hJ
  let ρ : ((ℕ → Bool) →ᵇ (H →L[ℂ] H)) →⋆ₐ[ℂ] (Lp H 2 ν →L[ℂ] Lp H 2 ν) :=
    FieldMultiplication.representation ν
  have mono : Monotone (fun n => (π.map n).range) := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨a,rfl⟩
    exact ⟨B.inclusion n a,π.compatible n a⟩
  let C := {F : (ℕ → Bool) →ᵇ (H →L[ℂ] H) | compensated hJ t hv * ρ F = ρ F * compensated hJ t hv}
  have hρ : Continuous ρ := by
    apply AddMonoidHomClass.continuous_of_bound ρ 1
    intro F
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le ρ F
  have closed : IsClosed C := isClosed_eq (continuous_const.mul hρ) (hρ.mul continuous_const)
  have cv : (π.localClosure : Set _) ⊆ C := by
    apply closure_minimal (t := C) _ closed
    rw [StarSubalgebra.coe_iSup_of_directed mono.directed_le]
    rintro _ hx
    obtain ⟨n,a,rfl⟩ := Set.mem_iUnion.mp hx
    exact (compensated_local hJ t hv n a).eq
  exact cv hF

/-- Each nonsingular involution preserves the sum of a measure and its translate.
This finite measure is equivalent to the original one. -/
private theorem symmetrize (μ : Measure Signs) (ht : Measure.QuasiMeasurePreserving (flip t) μ μ) :
    let η := μ + μ.map (flip t)
    μ ≤ η ∧ η ≪ μ ∧ MeasurePreserving (flip t) η η := by
  refine ⟨Measure.le_add_right le_rfl,Measure.AbsolutelyContinuous.add_left_iff.mpr
    ⟨Measure.AbsolutelyContinuous.rfl,ht.absolutelyContinuous⟩,ht.measurable,?_⟩
  rw [Measure.map_add _ _ ht.measurable,Measure.map_map ht.measurable ht.measurable]
  rw [show (flip t) ∘ (flip t) = id from funext (flip_twice t),Measure.map_id,add_comm]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A base projection in the measured algebra must be invariant almost everywhere
under each nonsingular finite change of signs. -/
theorem cut_stable_under_nonsingular_flip (μ : Measure Signs) [IsFiniteMeasure μ]
    (ht : Measure.QuasiMeasurePreserving (flip t) μ μ) (e : H) (he : e ≠ 0)
    {C : Set Signs} (hC : MeasurableSet C)
    (hp : FieldMultiplication.cut (H := H) μ hC ∈ bicommutant ((sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation μ))) : (flip t) ⁻¹' C =ᵐ[μ] C := by
  let η := μ + μ.map (flip t)
  obtain ⟨hle,hη,hpres⟩ := symmetrize t μ ht
  let D : Lp H 2 η →L[ℂ] Lp H 2 μ := restriction hle
  have inj : Function.Injective D := restriction_injective hle hη
  let R : Lp H 2 η →L[ℂ] Lp H 2 η := compensated hJ t hpres
  let Q := (D.comp R).comp (adjoint D)
  let P := FieldMultiplication.cut (H := H) μ hC
  let Pη := FieldMultiplication.cut (H := H) η hC
  have comm : P * Q = Q * P := by
    rw [← SetLike.mem_coe,coe_bicommutant] at hp
    apply Eq.symm
    apply hp Q
    rintro _ ⟨F,hF,rfl⟩
    have hf := (compensated_field hJ t hpres hF).eq
    change R.comp (FieldMultiplication.representation η F) = (FieldMultiplication.representation η F).comp R at hf
    change (FieldMultiplication.representation μ F).comp ((D.comp R).comp (adjoint D)) =
      ((D.comp R).comp (adjoint D)).comp (FieldMultiplication.representation μ F)
    apply ContinuousLinearMap.ext
    intro v
    calc
      FieldMultiplication.representation μ F (D (R (adjoint D v))) =
          D (FieldMultiplication.representation η F (R (adjoint D v))) :=
            (DFunLike.congr_fun (restriction_field hle F) _).symm
      _ = D (R (FieldMultiplication.representation η F (adjoint D v))) :=
            congrArg D (DFunLike.congr_fun hf _).symm
      _ = D (R (adjoint D (FieldMultiplication.representation μ F v))) :=
            congrArg (fun w => D (R w)) (DFunLike.congr_fun (adjoint_restriction_field hle F) v).symm
  have canc (v : Lp H 2 μ) : Pη (R (adjoint D v)) = R (Pη (adjoint D v)) := by
    apply inj
    calc
      D (Pη (R (adjoint D v))) = P (Q v) := DFunLike.congr_fun (restriction_cut (H := H) (μ := μ) (ν := η) hle hC) _
      _ = Q (P v) := DFunLike.congr_fun comm v
      _ = D (R (Pη (adjoint D v))) :=
        congrArg (fun w => D (R w)) (DFunLike.congr_fun (adjoint_restriction_cut (H := H) (μ := μ) (ν := η) hle hC) v)
  have commη (v : Lp H 2 η) : Pη (R v) = R (Pη v) :=
    (denseRange_adjoint D inj).induction_on (p := fun z => Pη (R z) = R (Pη z)) v (isClosed_eq (Pη.continuous.comp R.continuous)
      (R.continuous.comp Pη.continuous)) canc
  let E := Lp.const 2 η e
  have hE : E =ᵐ[η] Function.const Signs e := Lp.coeFn_const _ _ _
  have ha := compensated_ae hJ t hpres (Pη E)
  have eq := commη E
  change R (Pη E) =ᵐ[η] _ at ha
  rw [← eq] at ha
  apply hle.absolutelyContinuous.ae_eq
  filter_upwards [ha,FieldMultiplication.cut_ae η hC (R E),compensated_ae hJ t hpres E,
    hpres.quasiMeasurePreserving.ae_eq_comp (FieldMultiplication.cut_ae η hC E),
    hpres.quasiMeasurePreserving.ae_eq_comp hE] with s h₁ h₂ h₃ h₄ h₅
  change (flip t s ∈ C) = (s ∈ C)
  change Pη (R E) s = implementingFlip hJ t (Pη E (flip t s)) at h₁
  change Pη (R E) s = _ at h₂
  change R E s = _ at h₃
  change Pη E (flip t s) = _ at h₄
  change E (flip t s) = e at h₅
  have hne : implementingFlip hJ t e ≠ 0 := by
    intro hz
    have hi := DFunLike.congr_fun (implementingFlip_squared hJ t) e
    change implementingFlip hJ t (implementingFlip hJ t e) = e at hi
    exact he (by simpa [hz] using hi.symm)
  by_cases hs : s ∈ C <;> by_cases hf : flip t s ∈ C <;> simp_all [Set.indicator]

/-- For an ergodic, quasi-invariant probability, a base cut in the measured
algebra is either zero or the identity. This also applies to non-product probabilities. -/
theorem cut_trivial_of_ergodic (μ : Measure Signs) [IsProbabilityMeasure μ]
    (hn : ∀ u : Finset ℕ, Measure.QuasiMeasurePreserving (flip u) μ μ)
    (hz : ∀ C : Set Signs, MeasurableSet C → (∀ u : Finset ℕ, (flip u) ⁻¹' C =ᵐ[μ] C) →
      μ C = 0 ∨ μ Cᶜ = 0)
    (e : H) (he : e ≠ 0) {C : Set Signs} (hC : MeasurableSet C)
    (hp : FieldMultiplication.cut (H := H) μ hC ∈ bicommutant ((sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation μ))) :
    FieldMultiplication.cut (H := H) μ hC = 0 ∨ FieldMultiplication.cut (H := H) μ hC = 1 := by
  obtain hc | hc := hz C hC (fun u => cut_stable_under_nonsingular_flip hJ u μ (hn u) e he hC hp)
  · left
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [FieldMultiplication.cut_ae μ hC v,Lp.coeFn_zero H 2 μ,
      (measure_eq_zero_iff_ae_notMem.mp hc)] with s hs ho hk
    change FieldMultiplication.cut μ hC v s = (0 : Lp H 2 μ) s
    rw [hs,ho]
    simp [Set.indicator,hk]
  · right
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    have hm : ∀ᵐ s ∂μ, s ∈ C := ae_iff.mpr hc
    filter_upwards [FieldMultiplication.cut_ae μ hC v,hm] with s hs hin
    change FieldMultiplication.cut μ hC v s = v s
    simpa [Set.indicator,hin] using hs

end
end InvariantProjections.Tolerance
