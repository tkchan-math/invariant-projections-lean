import InvariantProjections.FairBinaryCompression

namespace InvariantProjections.Tolerance
open ContinuousLinearMap IspMinimal MeasureTheory
open scoped Classical
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- The norm closure of the uncompressed binary matrix units. -/
abbrev measuredBinaryAlgebra (μ : Measure (ℕ → Bool)) :=
  (StarAlgebra.adjoin ℂ {X : Lp H 2 μ →L[ℂ] Lp H 2 μ | ∃ (n : ℕ) (u v : Fin n → Bool),
    measuredLevel hJ μ n (B.binaryUnit n u v) = X}).topologicalClosure

/-- A binary matrix unit considered as an element of the norm-closed algebra. -/
def measuredBinaryUnit (μ : Measure (ℕ → Bool)) (n : ℕ) (u v : Fin n → Bool) :
    measuredBinaryAlgebra hJ μ :=
  ⟨measuredLevel hJ μ n (B.binaryUnit n u v),
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨n,u,v,rfl⟩)⟩

end
end InvariantProjections.Tolerance
