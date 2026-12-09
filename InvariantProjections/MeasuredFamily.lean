import InvariantProjections.MeasuredGenerator
import InvariantProjections.SupportEvaluation
import InvariantProjections.ContinuousFamily

namespace InvariantProjections
open MeasureTheory Filter
open scoped Topology InnerProductSpace BoundedContinuousFunction

theorem transitive_ne_zero_on_l2 (T : IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2)
    (ht : ∀ M : Submodule ℂ IspMinimal.ℓ2, IsClosed (M : Set IspMinimal.ℓ2) →
      (∀ v ∈ M, T v ∈ M) → M = ⊥ ∨ M = ⊤) : T ≠ 0 := by
  intro h
  subst T
  let e (i : ℕ) : IspMinimal.ℓ2 := lp.single 2 i (1 : ℂ)
  have he (i : ℕ) : e i ≠ 0 := by
    intro he
    have hi := congrArg (fun v : IspMinimal.ℓ2 => v i) he
    change (lp.single 2 i (1 : ℂ) : IspMinimal.ℓ2) i = 0 at hi
    rw [lp.single_apply_self] at hi
    exact one_ne_zero hi
  have ho : ⟪e 1,e 0⟫_ℂ = 0 := by
    rw [show e 1 = lp.single 2 1 (1 : ℂ) from rfl, lp.inner_single_left]
    change ⟪(1 : ℂ), (lp.single 2 (0 : ℕ) (1 : ℂ) : IspMinimal.ℓ2) 1⟫_ℂ = 0
    rw [lp.single_apply_ne _ _ _ (by decide), inner_zero_right]
  have hpair := zero_or_zero_of_moments (0 : IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2) ht
    (v := e 0) (w := e 1) (fun k => by cases k <;> simp [ho])
  exact hpair.elim (he 0) (he 1)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
/-- The all-probability mixture theorem for the representation determined by
a given positive embedding. It applies on the very same fibers as the word bases. -/
theorem measured_family_on
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IspMinimal.IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J) :
    let B := fastBudget generationBudget
    let π := Tolerance.sectionRepresentation (B := B) (J := J) hJ
    ∃ a : (ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2),
      (∀ n (A : B.Mat n), ‖π.map n A‖ = ‖A‖) ∧
      Tendsto π.stage atTop (𝓝 a) ∧
      ∀ (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ],
        let T := FieldMultiplication.representation μ a
        let M := bicommutant (π.localClosure.map
          (FieldMultiplication.representation μ))
        T ∈ M ∧ T ≠ 0 ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
          (∀ N : VonNeumannAlgebra (Lp IspMinimal.ℓ2 2 μ), T ∈ N → M ≤ N) ∧
          ∀ p ∈ M, IsStarProjection p → ((1-p)*T*p = 0 ↔ ∀ b ∈ M, Commute p b) := by
  obtain ⟨a,hiso,hl,hc,hq,hS,ht⟩ := common_field_on hJ
  refine ⟨a,hiso,hl,?_⟩
  intro μ _
  obtain ⟨hm,hc',hq',hg,hi⟩ := FieldMultiplication.measured_generator μ a _ hS hc hq ht
  exact ⟨hm,FieldMultiplication.representation_ne_zero μ (fun s => transitive_ne_zero_on_l2 (a s) (ht s)),
    hc',hq',hg,hi⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
/-- One generator for the signed dyadic matrix limit gives a nonzero
quasinilpotent generator with central invariant projections for every
probability measure on the sign space, including singular measures. -/
theorem exists_measured_family :
    let B := fastBudget generationBudget
    ∃ (π : MatrixRepresentation B ((ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2)))
      (a : (ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2)),
      (∀ n (A : B.Mat n), ‖π.map n A‖ = ‖A‖) ∧
      Tendsto π.stage atTop (𝓝 a) ∧
      ∀ (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ],
        let T := FieldMultiplication.representation μ a
        let M := bicommutant (π.localClosure.map
          (FieldMultiplication.representation μ))
        T ∈ M ∧ T ≠ 0 ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
          (∀ N : VonNeumannAlgebra (Lp IspMinimal.ℓ2 2 μ), T ∈ N → M ≤ N) ∧
          ∀ p ∈ M, IsStarProjection p → ((1-p)*T*p = 0 ↔ ∀ b ∈ M, Commute p b) := by
  let B := fastBudget generationBudget
  let tower := B.signedTower (fun _ => false)
  obtain ⟨J,hJ⟩ := IspMinimal.exists_embed tower.K tower.V tower.rank_lt
  obtain ⟨a,ha⟩ := measured_family_on (J := J) hJ
  exact ⟨Tolerance.sectionRepresentation (B := B) (J := J) hJ,a,ha⟩

end InvariantProjections
