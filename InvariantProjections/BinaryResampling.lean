import InvariantProjections.BinaryErgodicity

namespace InvariantProjections.BinaryProduct
open MeasureTheory ProbabilityTheory unitInterval TailFlips
open scoped ENNReal

noncomputable section
abbrev yes (p : unitInterval) : ℝ≥0∞ := toNNReal p
abbrev no (p : unitInterval) : ℝ≥0∞ := toNNReal (σ p)

/-- Resampling a single binary site expresses its product measure as a mixture
of the two products with that site fixed. The tail measure is identical in both summands. -/
theorem split_site (p : ℕ → unitInterval) (i : ℕ) :
    signs p = yes (p i) • signs (Function.update p i 1) + no (p i) • signs (Function.update p i 0) := by
  classical
  symm
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp only [smul_eq_mul,signs,Measure.infinitePi_pi _ (fun j _ => ht j)]
  have agree (c : unitInterval) (u : Finset ℕ) (hu : i ∉ u) :
      (∏ j ∈ u, bernoulliMeasure true false (Function.update p i c j) (t j)) =
        ∏ j ∈ u, bernoulliMeasure true false (p j) (t j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun he => hu (he ▸ hj)
    rw [Function.update_of_ne hji]
  have coeff : yes (p i) + no (p i) = 1 := by
    have h := (measure_univ : bernoulliMeasure true false (p i) Set.univ = 1)
    simpa [bernoulliMeasure_def,yes,no] using h
  by_cases hi : i ∈ s
  · have her : i ∉ s.erase i := Finset.notMem_erase i s
    rw [← Finset.insert_erase hi]
    simp only [Finset.prod_insert her,Function.update_self,bernoulliMeasure_one,
      bernoulliMeasure_zero,agree _ _ her]
    rw [← mul_assoc,← mul_assoc,← add_mul]
    apply congrArg (fun c : ℝ≥0∞ => c * ∏ j ∈ s.erase i, bernoulliMeasure true false (p j) (t j))
    simp [yes,no,bernoulliMeasure_def,Measure.add_apply,Measure.smul_apply]
    rfl
  · rw [agree _ _ hi,agree _ _ hi,← add_mul,coeff,one_mul]

/-- At every strictly nondegenerate site, replacing its weight by any new
binary weight gives an absolutely continuous product measure. -/
theorem update_absolutelyContinuous (p : ℕ → unitInterval) (i : ℕ) (q : unitInterval)
    (hp : yes (p i) ≠ 0) (hm : no (p i) ≠ 0) : signs (Function.update p i q) ≪ signs p := by
  apply Measure.AbsolutelyContinuous.mk
  intro A _ hz
  rw [split_site p i,Measure.add_apply,Measure.smul_apply,Measure.smul_apply] at hz
  have h₁ := (mul_eq_zero.mp (add_eq_zero.mp hz).1).resolve_left hp
  have h₀ := (mul_eq_zero.mp (add_eq_zero.mp hz).2).resolve_left hm
  rw [split_site (Function.update p i q) i,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp [Function.update_idem,h₁,h₀]

/-- The sign law after a finite flip is the product law with precisely those
one-site probabilities reflected. -/
theorem map_flip (p : ℕ → unitInterval) (t : Finset ℕ) :
    (signs p).map (flip t) = signs (fun i => if i ∈ t then σ (p i) else p i) := by
  let f (i : ℕ) (z : Bool) := if i ∈ t then !z else z
  change (Measure.infinitePi _).map (fun x i => f i (x i)) = Measure.infinitePi _
  rw [Measure.infinitePi_map_pi _ (fun i => measurable_of_countable (f i))]
  apply congrArg Measure.infinitePi
  funext i
  rw [map_bernoulliMeasure]
  by_cases h : i ∈ t
  · simp [f,h,bernoulliMeasure_def,add_comm]
  · simp [f,h]

/-- Every finite flip is nonsingular for an arbitrary sequence of strictly
interior site probabilities. No lower bound uniform in the sites is needed. -/
theorem flip_absolutelyContinuous (p : ℕ → unitInterval)
    (hp : ∀ i, yes (p i) ≠ 0) (hm : ∀ i, no (p i) ≠ 0) (t : Finset ℕ) :
    (signs p).map (flip t) ≪ signs p := by
  classical
  rw [map_flip]
  induction t using Finset.induction_on with
  | empty =>
    simpa using (Measure.AbsolutelyContinuous.rfl : signs p ≪ signs p)
  | @insert i t hi ih =>
    let q (j : ℕ) := if j ∈ t then σ (p j) else p j
    have eq : (fun j => if j ∈ insert i t then σ (p j) else p j) =
        Function.update q i (σ (p i)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [q,hj]
    rw [eq]
    apply (update_absolutelyContinuous q i _ (by simpa [q,hi] using hp i)
      (by simpa [q,hi] using hm i)).trans
    exact ih

theorem nonsingular_flip (p : ℕ → unitInterval)
    (hp : ∀ i, yes (p i) ≠ 0) (hm : ∀ i, no (p i) ≠ 0) (t : Finset ℕ) :
    Measure.QuasiMeasurePreserving (flip t) (signs p) (signs p) := by
  refine ⟨measurable_pi_iff.mpr ?_,flip_absolutelyContinuous p hp hm t⟩
  intro i
  exact (measurable_of_countable (fun z : Bool => if i ∈ t then !z else z)).comp
    (measurable_pi_apply i)

theorem finiteFlip_null_or_conull (p : ℕ → unitInterval) (C : Set Signs) (hC : MeasurableSet C)
    (hf : ∀ u : Finset ℕ, (flip u) ⁻¹' C =ᵐ[signs p] C) : signs p C = 0 ∨ signs p Cᶜ = 0 := by
  obtain hz | ho := ae_flip_zero_one p hC (fun g => by
    obtain ⟨u,hu⟩ := g.property
    change (fun x => (g.val : Equiv.Perm Signs) x) ⁻¹' C =ᵐ[signs p] C
    rw [← hu]
    exact hf u)
  · exact Or.inl hz
  · right
    rw [measure_compl hC (measure_ne_top _ _),ho,measure_univ,tsub_self]

end
end InvariantProjections.BinaryProduct
