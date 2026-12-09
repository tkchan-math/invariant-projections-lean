import InvariantProjections.BinaryCornerRepresentation
import InvariantProjections.MeasuredBinaryMatrices

namespace InvariantProjections.Tolerance
open ContinuousLinearMap InnerProductSpace IspMinimal MeasureTheory
open scoped Classical InnerProductSpace ComplexOrder
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- The fair reference functional is the normalized matrix trace on every
binary stage, for arbitrary complex matrices. -/
theorem fair_binary_matrix_trace [TopologicalSpace.SeparableSpace H]
    {Q : Lp H 2 BinaryProduct.fair →L[ℂ] Lp H 2 BinaryProduct.fair} (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ BinaryProduct.fair (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q)
    (n : ℕ) (a : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    let μ := BinaryProduct.fair
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    ⟪Ω,(measuredBinaryMatrix hJ μ n a).val Ω⟫_ℂ = (2⁻¹ : ℂ)^n * Matrix.trace a := by
  intro μ Ω
  have fixes : Q Ω = Ω := auxiliary_reference_fixes hJ μ weak
  have entry (u v : Fin n → Bool) :
      ⟪Ω,(measuredBinaryUnit hJ μ n u v).val Ω⟫_ℂ = if u = v then (2⁻¹ : ℂ)^n else 0 := by
    let b := measuredBinaryUnit hJ μ n u v
    have h := reference_corner_binary_state hJ μ proj weak n u v
    change ⟪Ω,(Q * b.val * Q) Ω⟫_ℂ = _ at h
    rw [← (measuredBinary_commutes hJ μ proj weak b).eq, mul_assoc, proj.isIdempotentElem.eq] at h
    change ⟪Ω,b.val (Q Ω)⟫_ℂ = _ at h
    rw [fixes] at h
    simpa [μ, Measure.real, BinaryProduct.fair_prefix_mass, ENNReal.toReal_pow] using h
  let φ : measuredBinaryAlgebra hJ μ →ₗ[ℂ] ℂ := {
    toFun := fun b => ⟪Ω,b.val Ω⟫_ℂ
    map_add' := fun x y => inner_add_right _ _ _
    map_smul' := fun z x => inner_smul_right _ _ z }
  change φ (∑ u, ∑ v, a u v • measuredBinaryUnit hJ μ n u v) = _
  simp only [map_sum, map_smul, smul_eq_mul, show ∀ u v, φ (measuredBinaryUnit hJ μ n u v) = _
    from entry]
  simp [mul_ite, Matrix.trace, Finset.mul_sum, mul_comm]

/-- The finite orbit map has exactly the normalized Hilbert--Schmidt
inner product in the fair representation, for any pair of matrices. -/
theorem fair_binary_matrix_inner [TopologicalSpace.SeparableSpace H]
    {Q : Lp H 2 BinaryProduct.fair →L[ℂ] Lp H 2 BinaryProduct.fair} (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ BinaryProduct.fair (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q)
    (n : ℕ) (a b : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    let μ := BinaryProduct.fair
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    let ρ := measuredBinaryMatrixHom hJ μ n
    ⟪(ρ a).val Ω,(ρ b).val Ω⟫_ℂ = (2⁻¹ : ℂ)^n * Matrix.trace (star a * b) := by
  intro μ Ω ρ
  have h := fair_binary_matrix_trace hJ proj weak n (star a * b)
  change ⟪Ω,(ρ (star a * b)).val Ω⟫_ℂ = _ at h
  rw [map_mul,map_star] at h
  change ⟪Ω,(ρ a).val.adjoint ((ρ b).val Ω)⟫_ℂ = _ at h
  rwa [adjoint_inner_right] at h

end
end InvariantProjections.Tolerance
