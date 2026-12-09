import InvariantProjections.ContinuousWordBasis
import InvariantProjections.TailMatrixAction
import InvariantProjections.MeasuredBasis

namespace InvariantProjections.Tolerance
open MeasureTheory IspMinimal TailBasis
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

include hJ in
/-- For the same signed matrix field, a single continuous choice of basis vectors
gives the coordinate unitary on the direct integral for every measure on sign space. -/
theorem exists_integral_word_coordinates :
    let I := Finset ℕ × Word (fun i => (B.site i).j)
    ∃ b : (ℕ → Bool) → HilbertBasis I ℂ H,
      (∀ i, Continuous (fun s => b s i)) ∧
      (∀ s t, b s t =
        signedJ (J := J) s (max (t.1.sup id + 1) (Classical.choose t.2.property))
          (B.wordBasis _ (fun i => (TailFlips.flip t.1 s i.val,t.2.val i.val)))) ∧
      ∀ μ : Measure (ℕ → Bool), ∃ U : Lp H 2 μ ≃ₗᵢ[ℂ] Lp (MeasuredBasis.Coeff I) 2 μ,
        ∀ v : Lp H 2 μ, U v =ᵐ[μ] fun s => (b s).repr (v s) := by
  obtain ⟨b,hc,hb⟩ := exists_continuous_fiber_basis hJ
  exact ⟨b,hc,hb,fun μ => MeasuredBasis.exists_unitary μ b (fun i => (hc i).aestronglyMeasurable)⟩

end
end InvariantProjections.Tolerance
