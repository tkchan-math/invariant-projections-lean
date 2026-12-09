import InvariantProjections.HilbertSumEquivalence
import InvariantProjections.MeasuredSpatialAmplification

namespace InvariantProjections.Tolerance
open ContinuousLinearMap InnerProductSpace IspMinimal MeasureTheory
open scoped Classical InnerProductSpace ComplexOrder
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H}
  (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Spatial realization on the GNS space of the fair binary trace. -/
def HasFairSpatialTracialGNS : Prop :=
    let μ := BinaryProduct.fair
    let S := measuredBinaryAlgebra hJ μ
    letI : IsClosed (S : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) := StarSubalgebra.isClosed_topologicalClosure _
    letI : PartialOrder S := CStarAlgebra.spectralOrder S
    letI : StarOrderedRing S := CStarAlgebra.spectralOrderedRing S
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
    ∃ f : S →ₚ[ℂ] ℂ,
      (∀ n a, f (measuredBinaryMatrixHom hJ μ n a) = (2⁻¹ : ℂ)^n * Matrix.trace a) ∧
      (∀ a b : S, f (a*b) = f (b*a)) ∧
      ∃ e : Lp H 2 μ ≃ₗᵢ[ℂ] lp (fun _ : ℕ => f.GNS) 2,
        M = pullVonNeumann e.conjStarAlgEquiv (spatialAmplification ℕ (bicommutant f.gnsStarAlgHom.range))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The fair measured algebra is a spatial amplification on the GNS space
of the normalized dyadic trace. For the specified reference projection, the
same positive functional is tracial on the entire binary algebra and is the
normalized matrix trace on every finite stage. -/
theorem fair_spatial_tracial_GNS {Q : Lp H 2 BinaryProduct.fair →L[ℂ] Lp H 2 BinaryProduct.fair}
    (memQ : Q ∈ bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation BinaryProduct.fair)))
    (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ BinaryProduct.fair (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q) :
    HasFairSpatialTracialGNS hJ := by
  unfold HasFairSpatialTracialGNS
  intro μ S M
  let _ : IsClosed (S : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) := StarSubalgebra.isClosed_topologicalClosure _
  let _ : PartialOrder S := CStarAlgebra.spectralOrder S
  let _ : StarOrderedRing S := CStarAlgebra.spectralOrderedRing S
  let K := (Q-1).ker
  let _ : CompleteSpace K := (Q-1).isClosed_ker.completeSpace_coe
  let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
  let η : K := ⟨Ω, sub_eq_zero.mpr (auxiliary_reference_fixes hJ μ weak)⟩
  let π := binaryCornerRepresentation hJ μ proj weak
  let f := vectorFunctional (A := S) π η
  have eval (a : S) : f a = ⟪Ω,a.val Ω⟫_ℂ := rfl
  refine ⟨f, fun n a => (eval _).trans (fair_binary_matrix_trace hJ proj weak n a),
    fun a b => (eval _).trans ((fair_binary_tracial hJ Q proj weak a b).trans (eval _).symm), ?_⟩
  let A := bicommutant f.gnsStarAlgHom.range
  let N := bicommutant π.range
  have base := measured_spatial_amplification hJ μ memQ proj weak
  let v := base.choose
  have cyclic := (binaryCorner_GNS hJ μ proj weak).2
  let u := cyclic.choose
  have hu' : A = pullVonNeumann u.conjStarAlgEquiv N := cyclic.choose_spec.2.2
  let w := hilbertSumUnitary ℕ u
  exact ⟨v.trans w.symm, pullVonNeumann_of_common_target v w M (spatialAmplification ℕ N)
    (spatialAmplification ℕ A) base.choose_spec (spatialAmplification_congr ℕ u A N hu')⟩

/-- The reference projection needed for the spatial GNS identification
exists on every compatible fair tower. -/
theorem fair_spatial_tracial_GNS_exists : HasFairSpatialTracialGNS hJ := by
  have corner := exists_fair_binary_reference_corner hJ
  have fin := corner.choose_spec.2.1
  exact fair_spatial_tracial_GNS hJ fin.1 fin.2.1 corner.choose_spec.2.2.1

end
end InvariantProjections.Tolerance
