import InvariantProjections.MeasuredAuxiliaryOperators
import InvariantProjections.WordMatrixRelations

namespace InvariantProjections.Tolerance
open MeasureTheory Filter IspMinimal TailBasis MeasuredBasis ContinuousLinearMap
open scoped InnerProductSpace Classical
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H}
  (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- The measured algebra contains a simultaneous system of complementary
matrix units. In binary and complementary word coordinates they act on the
complementary word, for every finite sign law. -/
theorem exists_measured_matrix_units (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] :
    let K := Word (fun i => (B.site i).j)
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
    ∃ (v : ∀ s : ℕ → Bool, HilbertBasis (Word s × K) ℂ H)
      (U : K → K → (Lp H 2 μ →L[ℂ] Lp H 2 μ)),
      (∀ a b, U a b ∈ M) ∧ (∀ a b, star (U a b) = U b a) ∧
      (∀ a b c d, U a b * U c d = if b = c then U a d else 0) ∧
      (∀ a b (x : Lp H 2 μ), U a b x =ᵐ[μ] fun s =>
        (v s).repr.symm.conjStarAlgEquiv (auxiliaryMatrixUnit (I := Word s) a b) (x s)) ∧
      (∀ a b, IsAuxiliaryWeakLimit hJ μ a b (U a b)) ∧
      ∀ x : Lp H 2 μ, (∀ a, U a a x = 0) → x = 0 := by
  intro K M
  obtain ⟨v,hv⟩ := exists_auxiliary_ae_action hJ
  choose U hU weak hact using hv μ
  let F (s : ℕ → Bool) (a b : K) := (v s).repr.symm.conjStarAlgEquiv
    (auxiliaryMatrixUnit (I := Word s) a b)
  have act (a b : K) (x : Lp H 2 μ) : U a b x =ᵐ[μ] fun s => F s a b (x s) := hact a b x
  have swap (s : ℕ → Bool) (a b : K) : F s b a = (F s a b).adjoint := by
    change (v s).repr.symm.conjStarAlgEquiv (auxiliaryMatrixUnit b a) =
      star ((v s).repr.symm.conjStarAlgEquiv (auxiliaryMatrixUnit a b))
    rw [← map_star,auxiliaryMatrixUnit_star]
  refine ⟨v,U,hU,?_,?_,act,weak,?_⟩
  · intro a b
    apply Eq.symm
    rw [star_eq_adjoint,eq_adjoint_iff]
    intro x y
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [act b a x,act a b y] with s hx hy
    rw [hx,hy,swap]
    exact adjoint_inner_left _ _ _
  · intro a b c d
    apply ContinuousLinearMap.ext
    intro x
    by_cases e : b = c
    · rw [ite_eq_left e]
      apply Lp.ext
      filter_upwards [act a b (U c d x),act c d x,act a d x] with s h1 h2 h3
      change U a b (U c d x) s = U a d x s
      rw [h1,h2,h3]
      change (F s a b * F s c d) (x s) = F s a d (x s)
      simp only [F,← map_mul,auxiliaryMatrixUnit_mul,ite_eq_left e]
    · rw [ite_eq_right e]
      apply Lp.ext
      filter_upwards [act a b (U c d x),act c d x,Lp.coeFn_zero H 2 μ]
        with s h1 h2 h0
      change U a b (U c d x) s = (0 : Lp H 2 μ) s
      rw [h1,h2,h0]
      change (F s a b * F s c d) (x s) = 0
      simp only [F,← map_mul,auxiliaryMatrixUnit_mul,ite_eq_right e,map_zero,zero_apply]

  · intro x hx
    have ha (a : K) : ∀ᵐ s ∂μ, F s a a (x s) = 0 := by
      have e := act a a x
      rw [hx] at e
      filter_upwards [e,Lp.coeFn_zero H 2 μ] with s h h0
      exact h.symm.trans h0
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr ha,Lp.coeFn_zero H 2 μ] with s h h0
    rw [h0]
    have hz : (v s).repr (x s) = 0 := by
      apply eq_zero_of_auxiliary_diagonals
      intro a
      have he := congrArg (v s).repr (h a)
      change (v s).repr ((v s).repr.symm (auxiliaryMatrixUnit a a ((v s).repr (x s)))) =
        (v s).repr 0 at he
      simpa only [LinearIsometryEquiv.apply_symm_apply,map_zero] using he
    exact (v s).repr.injective (hz.trans (map_zero _).symm)

end
end InvariantProjections.Tolerance
