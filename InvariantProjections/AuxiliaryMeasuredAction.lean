import InvariantProjections.AuxiliaryWeakLimit
import InvariantProjections.MeasuredWeakLimit

namespace InvariantProjections.Tolerance
open MeasureTheory Filter IspMinimal TailBasis MeasuredBasis
open scoped InnerProductSpace Topology BoundedContinuousFunction Classical

noncomputable section
variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- For any sign law, the measured local auxiliary matrices converge in every
matrix coefficient to the integral of the identity-binary, rank-one-complement
fiber coefficients. The same choice of fiber coordinates works for all laws. -/
theorem exists_auxiliary_integral_coefficients :
    let K := Word (fun i => (B.site i).j)
    ∃ v : ∀ s : ℕ → Bool, HilbertBasis (Word s × K) ℂ H,
      ∀ (μ : Measure (ℕ → Bool)) (a b : K) (x y : Lp H 2 μ),
        let T := fun s => (v s).repr.symm.conjStarAlgEquiv (auxiliaryMatrixUnit (I := Word s) a b)
        Integrable (fun s => ⟪y s,T s (x s)⟫_ℂ) μ ∧
        Tendsto (fun n => ⟪y,FieldMultiplication.representation μ
          (sectionHom hJ n (B.auxUnit n (restrict _ n a) (restrict _ n b))) x⟫_ℂ) atTop
        (𝓝 (∫ s, ⟪y s,T s (x s)⟫_ℂ ∂μ)) := by
  intro K
  choose v hv using exists_auxiliary_fiber_weak_limit hJ
  refine ⟨v,fun μ a b x y => ?_⟩
  intro T
  apply FieldMultiplication.integrable_and_measured_weak_coefficients μ _ T
  · intro n s
    exact ((sectionHom hJ n _).norm_coe_le_norm s).trans
      ((sectionHom_isometric hJ n _).le.trans (B.auxUnit_norm_le_one n _ _))
  · exact fun s => hv s a b

end
end InvariantProjections.Tolerance
