import InvariantProjections.FairFlips
import InvariantProjections.LegState

namespace InvariantProjections.Tolerance
open ContinuousLinearMap InnerProductSpace IspMinimal MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section

variable (B : Tolerance)

/-- The complementary reference projection is the sum of the rank-one projections
on all binary words with their complementary coordinates fixed at the reference. -/
theorem auxReferenceProjection_eq_sum (n : ℕ) :
    let v (u : Fin n → Bool) := B.wordBasis n (fun i => (u i, (B.site i.val).j))
    B.auxUnit n (B.auxReference n) (B.auxReference n) = ∑ u, rankOne ℂ (v u) (v u) := by
  intro v
  apply ContinuousLinearMap.coe_injective
  apply (B.wordBasis n).toBasis.ext
  intro w
  change B.auxUnit n _ _ (B.wordBasis n w) = (∑ u, rankOne ℂ (v u) (v u)) (B.wordBasis n w)
  rw [B.auxUnit_word, sum_apply]
  let u₀ : Fin n → Bool := fun i => (w i).1
  have eq (u : Fin n → Bool) : (fun i : Fin n => (u i, (B.site i.val).j)) = w ↔
      u = u₀ ∧ (fun i => (w i).2) = B.auxReference n := by
    constructor
    · intro h
      exact ⟨funext fun i => congrArg Prod.fst (congrFun h i),
        funext fun i => (congrArg Prod.snd (congrFun h i)).symm⟩
    · rintro ⟨rfl,h⟩
      exact funext fun i => Prod.ext rfl (congrFun h i).symm
  simp only [rankOne_apply, v, orthonormal_iff_ite.mp (B.wordBasis n).orthonormal, eq]
  by_cases hc : (fun i => (w i).2) = B.auxReference n
  · simp [hc, u₀]
  · simp [hc]

variable {B} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- The fair vector state is tracial on the reference corner at each finite level,
including products of compressions of arbitrary full matrices. -/
theorem fair_prefix_compressed_trace (n : ℕ) (A D : B.Mat n) :
    let q := B.auxUnit n (B.auxReference n) (B.auxReference n)
    let Ω := Lp.const 2 BinaryProduct.fair (J 0 (1 : ℂ))
    let π := fun a => FieldMultiplication.representation BinaryProduct.fair (sectionHom hJ n a)
    ⟪Ω, π (A * q * D) Ω⟫_ℂ = ⟪Ω, π (D * q * A) Ω⟫_ℂ := by
  intro q Ω π
  rw [show ⟪Ω, π (A * q * D) Ω⟫_ℂ = _ from fair_reference_state hJ n (A * q * D),
    show ⟪Ω, π (D * q * A) Ω⟫_ℂ = _ from fair_reference_state hJ n (D * q * A)]
  rw [← Finset.smul_sum, ← Finset.smul_sum]
  congr 1
  let v (u : Fin n → Bool) := B.wordBasis n (fun i => (u i, (B.site i.val).j))
  change ∑ u, ⟪v u, A (q (D (v u)))⟫_ℂ = ∑ u, ⟪v u, D (q (A (v u)))⟫_ℂ
  rw [show q = ∑ u, rankOne ℂ (v u) (v u) from B.auxReferenceProjection_eq_sum n]
  simp only [sum_apply, rankOne_apply, map_sum, map_smul, inner_sum, inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

end
end InvariantProjections.Tolerance
