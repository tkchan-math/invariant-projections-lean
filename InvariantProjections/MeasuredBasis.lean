import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

namespace InvariantProjections.MeasuredBasis
open MeasureTheory Filter
open scoped InnerProductSpace Topology

noncomputable section
variable {X I H : Type*} [MeasurableSpace X] [Countable I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (μ : Measure X) (b : X → HilbertBasis I ℂ H)
  (hb : ∀ i, AEStronglyMeasurable (fun s => b s i) μ)

abbrev Coeff (I : Type*) := lp (fun _ : I => ℂ) 2

include hb in
private theorem analysis_mem (v : Lp H 2 μ) : MemLp (fun s => (b s).repr (v s)) 2 μ := by
  classical
  have meas : AEStronglyMeasurable (fun s => (b s).repr (v s)) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset I))
      (f := fun F s => ∑ i ∈ F, (⟪b s i,v s⟫_ℂ • (lp.single 2 i (1 : ℂ) : Coeff I)))
    · intro F
      apply F.aestronglyMeasurable_fun_sum
      intro i _
      have hi : AEStronglyMeasurable (fun s => ⟪b s i,v s⟫_ℂ) μ :=
        (hb i).inner (Lp.aestronglyMeasurable v)
      exact hi.smul (aestronglyMeasurable_const (b := (lp.single 2 i (1 : ℂ) : Coeff I)))
    · apply ae_of_all
      intro s
      have eq (i : I) : ⟪b s i,v s⟫_ℂ • (lp.single 2 i (1 : ℂ) : Coeff I) =
          lp.single 2 i ((b s).repr (v s) i) := by
        rw [← lp.single_smul,(b s).repr_apply_apply,smul_eq_mul,mul_one]
      change HasSum (fun i : I => ⟪b s i,v s⟫_ℂ • (lp.single 2 i (1 : ℂ) : Coeff I)) _
      simp only [eq]
      exact lp.hasSum_single (p := 2) (by simp) ((b s).repr (v s))
  exact (Lp.memLp v).of_le meas (ae_of_all μ fun s => ((b s).repr.norm_map (v s)).le)

include hb in
private theorem synthesis_mem (w : Lp (Coeff I) 2 μ) :
    MemLp (fun s => (b s).repr.symm (w s)) 2 μ := by
  have meas : AEStronglyMeasurable (fun s => (b s).repr.symm (w s)) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset I))
      (f := fun F s => ∑ i ∈ F, ((w s) i • b s i))
    · intro F
      apply F.aestronglyMeasurable_fun_sum
      intro i _
      have hc : Continuous (fun f : Coeff I => f i) :=
        (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).continuous
      exact (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).smul (hb i)
    · exact ae_of_all μ fun s => (b s).hasSum_repr_symm (w s)
  exact (Lp.memLp w).of_le meas (ae_of_all μ fun s => ((b s).repr.symm.norm_map (w s)).le)

private def analyze (v : Lp H 2 μ) : Lp (Coeff I) 2 μ :=
  (analysis_mem μ b hb v).toLp _

private theorem analyze_ae (v : Lp H 2 μ) : analyze μ b hb v =ᵐ[μ] fun s => (b s).repr (v s) :=
  (analysis_mem μ b hb v).coeFn_toLp

include hb in
/-- A countable measurable field of orthonormal bases induces a unitary on the
whole direct integral. The construction sums the moving basis vectors in the Hilbert norm. -/
theorem exists_unitary :
    ∃ U : Lp H 2 μ ≃ₗᵢ[ℂ] Lp (Coeff I) 2 μ,
      ∀ v : Lp H 2 μ, U v =ᵐ[μ] fun s => (b s).repr (v s) := by
  let L : Lp H 2 μ →ₗ[ℂ] Lp (Coeff I) 2 μ := {
    toFun := analyze μ b hb
    map_add' := by
      intro v w
      apply Lp.ext
      filter_upwards [analyze_ae μ b hb (v+w),Lp.coeFn_add v w,
        Lp.coeFn_add (analyze μ b hb v) (analyze μ b hb w),analyze_ae μ b hb v,analyze_ae μ b hb w]
        with s h hw hsum hv₁ hv₂
      change analyze μ b hb (v+w) s = (analyze μ b hb v + analyze μ b hb w) s
      rw [h,hw,hsum]
      simp only [Pi.add_apply,map_add,hv₁,hv₂]
    map_smul' := by
      intro c v
      apply Lp.ext
      filter_upwards [analyze_ae μ b hb (c • v),Lp.coeFn_smul c v,
        Lp.coeFn_smul c (analyze μ b hb v),analyze_ae μ b hb v] with s h hw hsm hv
      change analyze μ b hb (c • v) s = (c • analyze μ b hb v) s
      rw [h,hw,hsm]
      simp only [Pi.smul_apply,map_smul,hv] }
  let U : Lp H 2 μ →ₗᵢ[ℂ] Lp (Coeff I) 2 μ := {
    toLinearMap := L
    norm_map' := by
      intro v
      have e : ∀ᵐ s ∂μ, ‖analyze μ b hb v s‖ = ‖v s‖ :=
        (analyze_ae μ b hb v).mono fun s h => h ▸ (b s).repr.norm_map (v s)
      exact le_antisymm (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.le))
        (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.ge)) }
  have surj : Function.Surjective U := by
    intro w
    let v := (synthesis_mem μ b hb w).toLp _
    refine ⟨v,Lp.ext ?_⟩
    filter_upwards [analyze_ae μ b hb v,(synthesis_mem μ b hb w).coeFn_toLp] with s h hv
    change analyze μ b hb v s = w s
    exact h.trans ((congrArg (b s).repr hv).trans ((b s).repr.apply_symm_apply _))
  exact ⟨LinearIsometryEquiv.ofSurjective U surj,analyze_ae μ b hb⟩

end
end InvariantProjections.MeasuredBasis
