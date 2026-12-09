import InvariantProjections.AuxiliaryMeasuredAction
import InvariantProjections.WeakOperatorRealization
import InvariantProjections.FieldIdentification

namespace InvariantProjections.Tolerance
open MeasureTheory Filter IspMinimal TailBasis MeasuredBasis
open scoped InnerProductSpace Topology BoundedContinuousFunction Classical
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- Weak operator convergence of the complementary prefix matrix units of the given tower. -/
def IsAuxiliaryWeakLimit (μ : Measure (ℕ → Bool)) (a b : Word (fun i => (B.site i).j))
    (U : Lp H 2 μ →L[ℂ] Lp H 2 μ) : Prop :=
  ∀ x y : Lp H 2 μ, Tendsto (fun n => ⟪x, FieldMultiplication.representation μ
    (sectionHom hJ n (B.auxUnit n (restrict _ n a) (restrict _ n b))) y⟫_ℂ)
    atTop (𝓝 ⟪x,U y⟫_ℂ)

/-- The full complementary word matrix units are realized by elements of the
actual measured von Neumann algebra, with their fiberwise matrix coefficients. -/
theorem exists_measured_auxiliary_weak_limits :
    let K := Word (fun i => (B.site i).j)
    ∃ v : ∀ s : ℕ → Bool, HilbertBasis (Word s × K) ℂ H,
      ∀ (μ : Measure (ℕ → Bool)) (a b : K),
        let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
        let T := fun s => (v s).repr.symm.conjStarAlgEquiv (auxiliaryMatrixUnit (I := Word s) a b)
        ∃ U ∈ M, IsAuxiliaryWeakLimit hJ μ a b U ∧
          ∀ x y : Lp H 2 μ, Integrable (fun s => ⟪x s,T s (y s)⟫_ℂ) μ ∧
          ⟪x,U y⟫_ℂ = ∫ s, ⟪x s,T s (y s)⟫_ℂ ∂μ := by
  intro K
  obtain ⟨v,hv⟩ := exists_auxiliary_integral_coefficients hJ
  refine ⟨v,fun μ a b => ?_⟩
  intro M T
  let π := sectionRepresentation hJ
  let ρ := FieldMultiplication.representation (H := H) μ
  let P (n : ℕ) := B.auxUnit n (restrict _ n a) (restrict _ n b)
  let A (n : ℕ) := ρ (sectionHom hJ n (P n))
  have mem (n : ℕ) : A n ∈ M := by
    have hl : sectionHom hJ n (P n) ∈ π.localClosure :=
      StarSubalgebra.le_topologicalClosure _ ((le_iSup (fun m => (π.map m).range) n) ⟨P n,rfl⟩)
    exact ((bicommutant_le_iff (π.localClosure.map ρ) M).mp (le_refl M)) ⟨_,hl,rfl⟩
  have bound (n : ℕ) : ‖A n‖ ≤ 1 := by
    exact (NonUnitalStarAlgHom.norm_apply_le ρ _).trans
      ((sectionHom_isometric hJ n _).le.trans (B.auxUnit_norm_le_one n _ _))
  obtain ⟨U,hU,eq⟩ := exists_weak_limit_in (l := atTop) M A mem bound
    (fun x y => ∫ s, ⟪x s,T s (y s)⟫_ℂ ∂μ) (fun x y => (hv μ a b y x).2)
  refine ⟨U,hU,?_,fun x y => ⟨(hv μ a b y x).1,eq x y⟩⟩
  intro x y
  rw [eq x y]
  exact (hv μ a b y x).2

theorem exists_measured_auxiliary_operators :
    let K := Word (fun i => (B.site i).j)
    ∃ v : ∀ s : ℕ → Bool, HilbertBasis (Word s × K) ℂ H,
      ∀ (μ : Measure (ℕ → Bool)) (a b : K),
        let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
        let T := fun s => (v s).repr.symm.conjStarAlgEquiv (auxiliaryMatrixUnit (I := Word s) a b)
        ∃ U ∈ M, ∀ x y : Lp H 2 μ, Integrable (fun s => ⟪x s,T s (y s)⟫_ℂ) μ ∧
          ⟪x,U y⟫_ℂ = ∫ s, ⟪x s,T s (y s)⟫_ℂ ∂μ := by
  obtain ⟨v,hv⟩ := exists_measured_auxiliary_weak_limits hJ
  refine ⟨v,fun μ a b => ?_⟩
  obtain ⟨U,hU,_,coeff⟩ := hv μ a b
  exact ⟨U,hU,coeff⟩

/-- For a finite sign law the limits act on every measured vector by the
complementary matrix units in one simultaneous choice of fiber coordinates. -/
theorem exists_auxiliary_ae_action [TopologicalSpace.SeparableSpace H] :
    let K := Word (fun i => (B.site i).j)
    ∃ v : ∀ s : ℕ → Bool, HilbertBasis (Word s × K) ℂ H,
      ∀ (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] (a b : K),
        let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
        let T := fun s => (v s).repr.symm.conjStarAlgEquiv (auxiliaryMatrixUnit (I := Word s) a b)
        ∃ U ∈ M, IsAuxiliaryWeakLimit hJ μ a b U ∧
          ∀ y : Lp H 2 μ, U y =ᵐ[μ] fun s => T s (y s) := by
  intro K
  obtain ⟨v,hv⟩ := exists_measured_auxiliary_weak_limits hJ
  refine ⟨v,fun μ _ a b => ?_⟩
  intro M T
  obtain ⟨U,hU,weak,h⟩ := hv μ a b
  exact ⟨U,hU,weak,FieldMultiplication.action_ae_of_integrated_coefficients μ T U
    (fun x y => (h x y).1) (fun x y => (h x y).2)⟩

end
end InvariantProjections.Tolerance
