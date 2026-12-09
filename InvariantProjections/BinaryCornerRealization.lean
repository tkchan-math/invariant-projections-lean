import InvariantProjections.ReferenceCornerAction
import InvariantProjections.ReferenceCornerGNS

namespace InvariantProjections.Tolerance
open ContinuousLinearMap MeasureTheory IspMinimal
open scoped Classical InnerProductSpace ComplexOrder
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- The same finite projection carries the fair dyadic matrix state, its
cyclic GNS representation, and the full corner of the measured algebra. -/
def HasFairTracialGNSCorner [TopologicalSpace.SeparableSpace H] : Prop :=
  let μ := BinaryProduct.fair
  let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
  let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
  ∃ (Q : Lp H 2 μ →L[ℂ] Lp H 2 μ) (fin : IsFiniteProjectionIn M Q)
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q),
    HasBinaryCornerGNS hJ μ fin.2.1 weak ∧
    (∀ n a, ⟪Ω,(measuredBinaryMatrixHom hJ μ n a).val Ω⟫_ℂ = (2⁻¹ : ℂ)^n * Matrix.trace a) ∧
    (∀ a b : measuredBinaryAlgebra hJ μ, ⟪Ω,(a*b).val Ω⟫_ℂ = ⟪Ω,(b*a).val Ω⟫_ℂ) ∧
    (let K := (Q-1).ker
     letI : CompleteSpace K := (Q-1).isClosed_ker.completeSpace_coe
     ∀ Y : K →L[ℂ] K, Y ∈ bicommutant (binaryCornerRepresentation hJ μ fin.2.1 weak).range ↔
       K.subtypeL.comp (Y.comp (projectToFixedSpace Q fin.2.1.isIdempotentElem)) ∈ M)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The fair vector state is the normalized trace on every matrix stage.
Its GNS unitary takes the binary bicommutant onto the full reference corner. -/
theorem exists_fair_tracial_GNS_corner [TopologicalSpace.SeparableSpace H] :
    HasFairTracialGNSCorner hJ := by
  unfold HasFairTracialGNSCorner
  intro μ M Ω
  have corner := exists_fair_binary_reference_corner hJ
  rcases corner with ⟨Q,_,fin,weak,_⟩
  refine ⟨Q,fin,weak,binaryCorner_GNS hJ μ fin.2.1 weak,?_,?_,?_⟩
  · exact fun n a => fair_binary_matrix_trace hJ fin.2.1 weak n a
  · exact fair_binary_tracial hJ Q fin.2.1 weak
  · intro K
    let _ : CompleteSpace K := (Q-1).isClosed_ker.completeSpace_coe
    exact binaryCorner_mem_iff_zeroExtension hJ μ fin.1 fin.2.1 weak

end
end InvariantProjections.Tolerance
