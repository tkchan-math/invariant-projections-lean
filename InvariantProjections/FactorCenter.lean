import InvariantProjections.Bicommutant
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

namespace InvariantProjections
open ContinuousLinearMap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra is a factor if its center consists of scalar operators. -/
def HasScalarCenter (M : VonNeumannAlgebra H) : Prop :=
  ∀ A ∈ M, (∀ T ∈ M, Commute A T) → ∃ z : ℂ, A = z • (1 : H →L[ℂ] H)

omit [CompleteSpace H] in
private theorem kernel_invariant_of_commute {a b : H →L[ℂ] H} (h : Commute a b) :
    a.ker ∈ Module.End.invtSubmodule b.toLinearMap := by
  intro x hx
  change a (b x) = 0
  exact (congrArg (fun T : H →L[ℂ] H => T x) h.eq).trans
    ((congrArg b (show a x = 0 from hx)).trans (map_zero b))

private theorem scalar_of_trivial_kernel_projections [Nontrivial H] (A : H →L[ℂ] H)
    (self : IsSelfAdjoint A)
    (trivial : ∀ f : ℝ → ℝ, (cfc f A).ker = ⊥ ∨ (cfc f A).ker = ⊤) :
    ∃ r : ℝ, A = algebraMap ℝ (H →L[ℂ] H) r := by
  obtain ⟨a,ha⟩ := (ContinuousFunctionalCalculus.spectrum_nonempty A self :
    (spectrum ℝ A).Nonempty)
  have single (x y : ℝ) (hx : x ∈ spectrum ℝ A) (hy : y ∈ spectrum ℝ A) : ¬ x < y := by
    intro hxy
    let m := (x + y) / 2
    let f (t : ℝ) := max (m - t) 0
    let g (t : ℝ) := max (t - m) 0
    have hf : Continuous f := (continuous_const.sub continuous_id).max continuous_const
    have hg : Continuous g := (continuous_id.sub continuous_const).max continuous_const
    have fpos : 0 < f x := lt_of_lt_of_le (by dsimp [m]; linarith : 0 < m-x) (le_max_left _ _)
    have gpos : 0 < g y := lt_of_lt_of_le (by dsimp [m]; linarith : 0 < y-m) (le_max_left _ _)
    have nonzero (u : ℝ → ℝ) (hu : Continuous u) {t : ℝ} (ht : t ∈ spectrum ℝ A)
        (pos : 0 < u t) : cfc u A ≠ 0 := by
      intro h
      have h' : cfc u A = cfc (fun _ : ℝ => 0) A := h.trans (cfc_const_zero ℝ A).symm
      exact pos.ne' (eqOn_of_cfc_eq_cfc h' hu.continuousOn continuousOn_const self ht)
    have fg : cfc f A * cfc g A = 0 := by
      rw [← cfc_mul f g A hf.continuousOn hg.continuousOn, ← cfc_const_zero (R := ℝ) A]
      apply cfc_congr
      intro t _
      by_cases ht : t ≤ m
      · simp [g, max_eq_right (sub_nonpos.mpr ht)]
      · simp [f, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht))]
    rcases trivial f with hk | hk
    · apply nonzero g hg hy gpos
      apply ContinuousLinearMap.ext
      intro v
      have hv : cfc g A v ∈ (cfc f A).ker :=
        congrArg (fun S : H →L[ℂ] H => S v) fg
      rwa [hk] at hv
    · exact nonzero f hf hx fpos (ContinuousLinearMap.ext fun v =>
        show cfc f A v = 0 from (show v ∈ (cfc f A).ker by rw [hk]; trivial))
  refine ⟨a, CFC.eq_algebraMap_of_spectrum_subset_singleton A a ?_ self⟩
  intro b hb
  exact le_antisymm (le_of_not_gt (single a b ha hb)) (le_of_not_gt (single b a hb ha))

/-- The projection onto the kernel of a continuous real function of a central
selfadjoint operator is again a central projection. Thus the usual projection
criterion for a factor forces every central selfadjoint operator to be scalar. -/
theorem central_selfAdjoint_scalar [Nontrivial H] (M : VonNeumannAlgebra H)
    (noProj : ∀ p ∈ M, IsStarProjection p → (∀ T ∈ M, Commute p T) → p = 0 ∨ p = 1)
    (A : H →L[ℂ] H) (mem : A ∈ M) (self : IsSelfAdjoint A)
    (central : ∀ T ∈ M, Commute A T) :
    ∃ r : ℝ, A = algebraMap ℝ (H →L[ℂ] H) r := by
  apply scalar_of_trivial_kernel_projections A self
  intro f
  let a := cfc f A
  let K := a.ker
  let _ : CompleteSpace K := a.isClosed_ker.completeSpace_coe
  let P := K.starProjection
  have proj : IsStarProjection P := isStarProjection_starProjection
  have pmem : P ∈ M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff proj M).mpr
    intro T hT
    rw [show P.range = K from K.range_starProjection]
    have hAT : Commute A T := (VonNeumannAlgebra.mem_commutant_iff.mp hT A mem)
    exact kernel_invariant_of_commute (hAT.cfc_real f)
  have inv (T : H →L[ℂ] H) (hT : T ∈ M) : K ∈ Module.End.invtSubmodule T.toLinearMap :=
    kernel_invariant_of_commute ((central T hT).cfc_real f)
  have pc (T : H →L[ℂ] H) (hT : T ∈ M) : Commute P T := by
    apply ContinuousLinearMap.ext
    intro x
    change K.starProjection (T x) = T (K.starProjection x)
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact inv T hT (K.starProjection_apply_mem x)
    · rw [← map_sub]
      exact orthogonal_mem_invtSubmodule (inv (star T) (M.star_mem' hT))
        (K.sub_starProjection_mem_orthogonal x)
  rcases noProj P pmem proj pc with h | h
  · left
    change K = ⊥
    rw [← K.range_starProjection, show K.starProjection = 0 from h]
    simp
  · right
    change K = ⊤
    rw [← K.range_starProjection, show K.starProjection = 1 from h]
    exact LinearMap.range_eq_top.mpr fun x => ⟨x,rfl⟩

open scoped ComplexStarModule in
/-- A concrete complex von Neumann algebra with only trivial central
projections has scalar center. -/
theorem hasScalarCenter_of_trivial_projections [Nontrivial H] (M : VonNeumannAlgebra H)
    (noProj : ∀ p ∈ M, IsStarProjection p → (∀ T ∈ M, Commute p T) → p = 0 ∨ p = 1) :
    HasScalarCenter M := by
  intro A mem central
  let E := H →L[ℂ] H
  have starCentral (T : E) (hT : T ∈ M) : Commute (star A) T := by
    change star A * T = T * star A
    simpa only [star_mul, star_star] using congrArg star (central (star T) (M.star_mem' hT)).eq.symm
  have realMem : (ℜ A : E) ∈ M := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact M.toStarSubalgebra.smul_mem (M.add_mem mem (M.star_mem' mem)) _
  have imagMem : (ℑ A : E) ∈ M := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact M.toStarSubalgebra.smul_mem
      (M.toStarSubalgebra.smul_mem (M.toStarSubalgebra.sub_mem mem (M.star_mem' mem)) _) _
  obtain ⟨r,hr⟩ := central_selfAdjoint_scalar M noProj _ realMem (ℜ A).property (fun T hT => by
    rw [realPart_apply_coe]
    exact ((central T hT).add_left (starCentral T hT)).smul_left _)
  obtain ⟨s,hs⟩ := central_selfAdjoint_scalar M noProj _ imagMem (ℑ A).property (fun T hT => by
    rw [imaginaryPart_apply_coe]
    exact (((central T hT).sub_left (starCentral T hT)).smul_left _).smul_left _)
  refine ⟨(r : ℂ) + Complex.I * (s : ℂ), ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart A]
  rw [hr,hs,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, add_smul]

end InvariantProjections
