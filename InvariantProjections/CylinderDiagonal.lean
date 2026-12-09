import InvariantProjections.RegularRelation
import InvariantProjections.CylinderTotality
import InvariantProjections.StrongClosure

namespace InvariantProjections.TailFlips
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace Topology

/-- In the regular representation from Lemma 5.1, a von Neumann algebra
containing the cylinder projections contains every Borel left-coordinate
projection. Countable disjoint unions are weak limits of finite sums. -/
theorem leftCut_mem_of_cylinders (μ : Measure Signs) (N : VonNeumannAlgebra (RegularSpace μ))
    (cyl : ∀ (B : Set Signs) (hB : B ∈ BinaryProduct.binaryCylinders),
      leftCut μ (MeasurableSet.of_mem_measurableCylinders hB) ∈ N) :
    ∀ (Y : Set Signs) (hY : MeasurableSet Y), leftCut μ hY ∈ N := by
  classical
  let m := rightCounting μ
  intro Y hY
  refine MeasurableSpace.induction_on_inter (C := fun _ h => leftCut μ h ∈ N)
    (s := BinaryProduct.binaryCylinders) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ cyl ?_ ?_ Y hY
  · have eq : leftCut μ (MeasurableSet.empty : MeasurableSet (∅ : Set Signs)) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      apply Lp.ext
      filter_upwards [FieldMultiplication.cut_ae m (MeasurableSet.empty.preimage measurable_fst) v,
        Lp.coeFn_zero ℂ 2 m] with z hc hz
      change leftCut μ MeasurableSet.empty v z = _ at hc
      exact (hc.trans (Set.indicator_of_notMem (by simp) _)).trans hz.symm
    rw [eq]
    exact N.zero_mem
  · intro B hB mem
    have eq : leftCut μ hB.compl = 1 - leftCut μ hB := by
      apply ContinuousLinearMap.ext
      intro v
      apply Lp.ext
      filter_upwards [FieldMultiplication.cut_ae m (hB.compl.preimage measurable_fst) v,
        FieldMultiplication.cut_ae m (hB.preimage measurable_fst) v,
        Lp.coeFn_sub v (leftCut μ hB v)] with z hc hb hs
      change leftCut μ hB.compl v z = _ at hc
      change leftCut μ hB v z = _ at hb
      change leftCut μ hB.compl v z = (v - leftCut μ hB v) z
      rw [hc,hs]
      by_cases hz : z.1 ∈ B <;> simp [Set.indicator,hz] at hb ⊢ <;> simp only [hb,sub_zero,sub_self]
    rw [eq]
    exact N.toStarSubalgebra.sub_mem N.one_mem mem
  · intro B disj hB mem
    let A (F : Finset ℕ) := ∑ i ∈ F, leftCut μ (hB i)
    apply mem_of_weak_limit (l := atTop) N (A := A) (fun F => N.toStarSubalgebra.sum_mem fun i _ => mem i)
    intro v w
    have series := hasSum_integral_iUnion (μ := m)
      (s := fun i => Prod.fst ⁻¹' B i) (f := fun z => ⟪w z, v z⟫_ℂ)
      (fun i => (hB i).preimage measurable_fst) (fun _ _ hij => (disj hij).preimage _)
      (L2.integrable_inner w v).integrableOn
    change Tendsto (fun F : Finset ℕ => ∑ i ∈ F, ∫ z in Prod.fst ⁻¹' B i, ⟪w z,v z⟫_ℂ ∂m)
      atTop (𝓝 (∫ z in ⋃ i, Prod.fst ⁻¹' B i, ⟪w z,v z⟫_ℂ ∂m)) at series
    change Tendsto (fun F : Finset ℕ => ⟪w, A F v⟫_ℂ) atTop (𝓝 ⟪w, leftCut μ (.iUnion hB) v⟫_ℂ)
    simpa only [A, sum_apply, inner_sum, leftCut, FieldMultiplication.inner_cut,
      Set.preimage_iUnion] using series

/-- The same regular algebra results if the starting diagonal generators
are only cylinder cuts. The von Neumann closure includes their linear span. -/
theorem regularAlgebra_eq_cylinder_generated (μ : Measure Signs) :
    regularAlgebra μ = bicommutant (StarAlgebra.adjoin ℂ
      (Set.range (leftShift μ) ∪ {T | ∃ (B : Set Signs) (hB : B ∈ BinaryProduct.binaryCylinders),
        leftCut μ (MeasurableSet.of_mem_measurableCylinders hB) = T})) := by
  let C := Set.range (leftShift μ) ∪ {T | ∃ (B : Set Signs) (hB : B ∈ BinaryProduct.binaryCylinders),
    leftCut μ (MeasurableSet.of_mem_measurableCylinders hB) = T}
  let N := bicommutant (StarAlgebra.adjoin ℂ C)
  have incl {T} (h : T ∈ C) : T ∈ N :=
    ((bicommutant_le_iff _ _).mp le_rfl) (StarAlgebra.subset_adjoin ℂ _ h)
  apply le_antisymm
  · apply (bicommutant_le_iff _ _).mpr
    apply StarAlgebra.adjoin_le
    rintro _ (⟨g,rfl⟩ | ⟨Y,hY,rfl⟩)
    · exact incl (Or.inl ⟨g,rfl⟩)
    · exact leftCut_mem_of_cylinders μ N (fun B hB => incl (Or.inr ⟨B,hB,rfl⟩)) Y hY
  · apply (bicommutant_le_iff _ _).mpr
    apply StarAlgebra.adjoin_le
    rintro _ (⟨g,rfl⟩ | ⟨_,hY,rfl⟩)
    · exact ((bicommutant_le_iff _ _).mp le_rfl)
        (StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨g,rfl⟩))
    · exact leftCut_mem μ (MeasurableSet.of_mem_measurableCylinders hY)

end InvariantProjections.TailFlips
