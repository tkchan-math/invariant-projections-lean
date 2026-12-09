import InvariantProjections.FairFlips
import InvariantProjections.ReferenceOrbit
import InvariantProjections.Localization

namespace InvariantProjections.Tolerance
open MeasureTheory IspMinimal ContinuousLinearMap
open scoped Classical InnerProductSpace
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- The reference corner of the actual fair algebra contains arbitrarily large
linearly independent families. Applying the compressed operators to the reference
vector gives disjoint nonzero cylinder sections. -/
theorem fair_corner_independent {Q : Lp H 2 BinaryProduct.fair →L[ℂ] Lp H 2 BinaryProduct.fair}
    (hQ : Q ∈ bicommutant ((sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation BinaryProduct.fair)))
    (proj : IsStarProjection Q) (fixes : Q (Lp.const 2 BinaryProduct.fair (J 0 (1 : ℂ))) =
      Lp.const 2 BinaryProduct.fair (J 0 (1 : ℂ))) (n : ℕ) :
    let μ := BinaryProduct.fair
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
    ∃ A : (Fin n → Bool) → (Lp H 2 μ →L[ℂ] Lp H 2 μ), LinearIndependent ℂ A ∧
      ∀ w, A w ∈ M ∧ Q * A w = A w ∧ A w * Q = A w := by
  intro μ M
  let c := J 0 (1 : ℂ)
  let Ω := Lp.const 2 μ c
  let C (w : Fin n → Bool) := BinaryProduct.readPrefix n ⁻¹' {w}
  have hm (w) : MeasurableSet (C w) :=
    (measurable_pi_iff.mpr fun i : Fin n => measurable_pi_apply i.val) (measurableSet_singleton w)
  let v (w) := indicatorConstLp 2 (hm w) (measure_ne_top μ _) c
  have pos (w) : 0 < μ.real (C w) := by
    apply ENNReal.toReal_pos _ (measure_ne_top μ _)
    rw [show μ (C w) = (2⁻¹ : ENNReal)^n from BinaryProduct.fair_prefix_mass n w]
    simp
  have hc : ‖c‖ = 1 := reference_vector_norm J
  have nonzero (w) : v w ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [show ‖v w‖ = _ from norm_indicatorConstLp (by norm_num) (by norm_num),hc,one_mul]
    exact (Real.rpow_pos_of_pos (pos w) _).ne'
  have independent : LinearIndependent ℂ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero nonzero
    intro i j hij
    have dis : C i ∩ C j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun s hs =>
      hij ((show BinaryProduct.readPrefix n s = i from hs.1).symm.trans hs.2)
    change ⟪indicatorConstLp 2 _ _ c,indicatorConstLp 2 _ _ c⟫_ℂ = 0
    rw [L2.inner_indicatorConstLp_indicatorConstLp,dis]
    simp
  have cut (w) : FieldMultiplication.cut μ (hm w) Ω = v w := by
    apply Lp.ext
    filter_upwards [FieldMultiplication.cut_ae μ (hm w) Ω,Lp.coeFn_const 2 μ c,
      (@indicatorConstLp_coeFn _ _ _ 2 μ _ (C w) (hm w) (measure_ne_top μ _) c)]
      with s hs hΩ hv
    change Ω s = c at hΩ
    rw [hs,hv]
    by_cases h : s ∈ C w <;> simp [Set.indicator,h,hΩ]
  have fixed (w) : Q (v w) = v w := by
    rw [← cut w]
    have comm := FieldMultiplication.cut_commutes_bicommutant μ
      (sectionRepresentation hJ).localClosure hQ (hm w)
    exact (congrArg (fun a : Lp H 2 μ →L[ℂ] Lp H 2 μ => a Ω) comm.eq.symm).trans
      (congrArg (FieldMultiplication.cut μ (hm w)) fixes)
  have localAction (w : Fin n → Bool) : ∃ a ∈ M, a Ω = v w := by
    obtain ⟨A,hA⟩ := exists_local_reference_action hJ n {w}
      (fun z i => (z i,(B.site i.val).j))
    let f := sectionHom hJ n A
    refine ⟨FieldMultiplication.representation μ f,?_,?_⟩
    · apply ((bicommutant_le_iff _ M).mp le_rfl)
      refine ⟨f,StarSubalgebra.le_topologicalClosure _ ?_,rfl⟩
      exact (le_iSup (fun m => ((sectionRepresentation hJ).map m).range) n) ⟨A,rfl⟩
    · apply Lp.ext
      filter_upwards [FieldMultiplication.operator_ae μ f Ω,Lp.coeFn_const 2 μ c,
        (@indicatorConstLp_coeFn _ _ _ 2 μ _ (C w) (hm w) (measure_ne_top μ _) c)]
        with s hs hΩ hv
      change Ω s = c at hΩ
      change v w s = (C w).indicator (fun _ => c) s at hv
      change FieldMultiplication.operator μ f Ω s = v w s
      rw [hs,hΩ,hv]
      change sectionHom hJ n A s (J 0 (1 : ℂ)) = _
      rw [hA]
      by_cases h : s ∈ C w
      · have hz : BinaryProduct.readPrefix n s ∈ ({w} : Set (Fin n → Bool)) := h
        rw [ite_eq_left hz,Set.indicator_of_mem h]
        exact reference_vector_at_level hJ s n
      · have hz : BinaryProduct.readPrefix n s ∉ ({w} : Set (Fin n → Bool)) := h
        rw [ite_eq_right hz,Set.indicator_of_notMem h]
  choose a mem act using localAction
  let D (w) := (Q * a w) * Q
  have image (w) : D w Ω = v w := by
    change Q (a w (Q Ω)) = v w
    rw [fixes,act,fixed]
  let eval : (Lp H 2 μ →L[ℂ] Lp H 2 μ) →ₗ[ℂ] Lp H 2 μ :=
    { toFun := fun a => a Ω, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨D,LinearIndependent.of_comp eval ?_,fun w => ⟨M.mul_mem (M.mul_mem hQ (mem w)) hQ,?_,?_⟩⟩
  · rw [show eval ∘ D = v from funext image]
    exact independent
  · change Q * (Q * a w * Q) = _
    rw [← mul_assoc,← mul_assoc,proj.isIdempotentElem.eq]
  · change (Q * a w * Q) * Q = _
    rw [mul_assoc (Q * a w),proj.isIdempotentElem.eq]

end
end InvariantProjections.Tolerance
