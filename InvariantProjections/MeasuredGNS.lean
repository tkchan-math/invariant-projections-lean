import InvariantProjections.ReferenceOrbit
import InvariantProjections.CyclicGNS

namespace InvariantProjections.Tolerance
open MeasureTheory IspMinimal
open scoped InnerProductSpace ComplexOrder BoundedContinuousFunction

noncomputable section
variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Identify the actual direct integral with the GNS representation of its
reference state. The unitary intertwines every element of the norm-closed matrix algebra. -/
theorem measured_GNS (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    let S := (sectionRepresentation hJ).localClosure
    letI : IsClosed (S : Set ((ℕ → Bool) →ᵇ (H →L[ℂ] H))) := StarSubalgebra.isClosed_topologicalClosure _
    letI : PartialOrder S := CStarAlgebra.spectralOrder S
    letI : StarOrderedRing S := CStarAlgebra.spectralOrderedRing S
    let π := (FieldMultiplication.representation (H := H) μ).comp S.subtype
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    HasVectorGNSModel (A := S) (H := Lp H 2 μ) π Ω := by
  intro S π Ω
  let _ : IsClosed (S : Set ((ℕ → Bool) →ᵇ (H →L[ℂ] H))) := StarSubalgebra.isClosed_topologicalClosure _
  let _ : PartialOrder S := CStarAlgebra.spectralOrder S
  let _ : StarOrderedRing S := CStarAlgebra.spectralOrderedRing S
  apply hasVectorGNSModel_of_denseRange (A := S) (H := Lp H 2 μ)
  exact reference_denseRange hJ μ

end
end InvariantProjections.Tolerance
