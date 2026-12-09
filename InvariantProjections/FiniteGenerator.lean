import Minimal.Blocks
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace InvariantProjections

open IspMinimal Polynomial Module
open InnerProductSpace ContinuousLinearMap

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- If the local algebra contains the rank-one operator on a cyclic vector,
then its left and right translates give all matrix units. -/
theorem adjoin_eq_top_of_cyclic_rankOne {T : K →L[ℂ] K} {e : K}
    (cyclic : ∀ x : K, ∃ p : ℂ[X], aeval T p e = x)
    (he : rankOne ℂ e e ∈ StarAlgebra.adjoin ℂ ({T} : Set (K →L[ℂ] K))) :
    StarAlgebra.adjoin ℂ ({T} : Set (K →L[ℂ] K)) = ⊤ := by
  classical
  let S := StarAlgebra.adjoin ℂ ({T} : Set (K →L[ℂ] K))
  have polys (p : ℂ[X]) : aeval T p ∈ S := by
    have hle : Algebra.adjoin ℂ ({T} : Set (K →L[ℂ] K)) ≤ S.toSubalgebra :=
      Algebra.adjoin_le (StarAlgebra.subset_adjoin ℂ _)
    exact hle (p.aeval_mem_adjoin_singleton ℂ T)
  have allRank (x y : K) : rankOne ℂ x y ∈ S := by
    obtain ⟨p,rfl⟩ := cyclic x
    obtain ⟨q,rfl⟩ := cyclic y
    have hs : star (aeval T q) ∈ S := star_mem (polys q)
    have h : aeval T p * rankOne ℂ e e * star (aeval T q) ∈ S :=
      S.mul_mem (S.mul_mem (polys p) he) hs
    simpa only [ContinuousLinearMap.mul_def, comp_rankOne, rankOne_comp, star_eq_adjoint,
      adjoint_adjoint] using h
  apply top_unique
  intro A _
  let b := stdOrthonormalBasis ℂ K
  have hdecomp : A = ∑ i, rankOne ℂ (A (b i)) (b i) := by
    conv_lhs => rw [← mul_one A, one_def, ← b.sum_rankOne_eq_id]
    simp only [Finset.mul_sum, ContinuousLinearMap.mul_def, comp_rankOne]
  rw [hdecomp]
  exact S.sum_mem fun i _ => allRank _ _

omit [FiniteDimensional ℂ K] in
/-- In a cyclic nilpotent block, any vector that survives the penultimate power
is cyclic. This passes cyclicity from the initial vector to the right vector
of the rank-one penultimate power. -/
theorem cyclic_of_penultimate_ne_zero {T : K →L[ℂ] K} {m : ℕ} (block : IsBlock T (m + 1))
    {e : K} (survives : (T ^ m) e ≠ 0) : ∀ x : K, ∃ p : ℂ[X], aeval T p e = x := by
  have nilp := block.pow_eq_zero
  obtain ⟨v,cyc,ann⟩ := block
  obtain ⟨g,hg⟩ := cyc e
  have hcop : IsCoprime ((X : ℂ[X]) ^ (m + 1)) g := by
    apply IsCoprime.pow_left
    apply (irreducible_X (R := ℂ)).coprime_iff_not_dvd.2
    rintro ⟨h, rfl⟩
    apply survives
    rw [← hg, map_mul, aeval_X]
    change (T ^ m * (T * aeval T h)) v = 0
    rw [← mul_assoc, ← pow_succ, nilp, zero_mul]
    rfl
  obtain ⟨a,b,hab⟩ := hcop
  have hleft : aeval T b * aeval T g = 1 := by
    have h := congrArg (aeval T) hab
    simpa only [map_add, map_mul, map_pow, aeval_X, nilp, mul_zero, zero_add, map_one] using h
  intro x
  obtain ⟨p,hp⟩ := cyc x
  refine ⟨p * b, ?_⟩
  rw [← hg, map_mul, ← hp]
  change ((aeval T p * aeval T b) * aeval T g) v = aeval T p v
  rw [mul_assoc, hleft, mul_one]

/-- Identify the penultimate power as one rank-one operator using the
coordinate at the start of the nilpotent chain. -/
theorem penultimate_rankOne {T : K →L[ℂ] K} {m : ℕ} (block : IsBlock T (m + 1)) :
    ∃ u e : K, T ^ m = rankOne ℂ u e ∧ u ≠ 0 ∧ e ≠ 0 := by
  classical
  have hnil := block.pow_eq_zero
  have hdim := block.finrank_eq
  obtain ⟨v,hcyc,hann⟩ := block
  let vec := fun i : Fin (m + 1) => (T ^ (i : ℕ)) v
  have hs := span_pow_of_cyclic hnil hcyc
  have hi : LinearIndependent ℂ vec :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hs.ge (by simp [hdim])
  let b := Basis.mk hi hs.ge
  have hb (i : Fin (m + 1)) : b i = (T ^ (i : ℕ)) v := Basis.mk_apply _ _ i
  let f := (b.coord 0).toContinuousLinearMap
  let e := (InnerProductSpace.toDual ℂ K).symm f
  have dual (i : Fin (m + 1)) : inner ℂ e (b i) = if i = 0 then 1 else 0 := by
    rw [show inner ℂ e (b i) = f (b i) from InnerProductSpace.toDual_symm_apply]
    change b.repr (b i) 0 = _
    rw [b.repr_self, Finsupp.single_apply]
  have hu : (T ^ m) v ≠ 0 := by
    rw [← show b (Fin.last m) = (T ^ m) v from hb _]
    exact b.ne_zero _
  have he : e ≠ 0 := by
    intro h
    simpa [h] using dual 0
  refine ⟨(T ^ m) v, e, ?_, hu, he⟩
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro i
  change (T ^ m) (b i) = rankOne ℂ _ e (b i)
  rw [rankOne_apply, dual, hb]
  by_cases h : i = 0
  · subst i; simp
  · have hpos : 0 < i.val := by
      by_contra! hn
      exact h (Fin.ext (show i.val = 0 by omega))
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hx : T ^ (m + i.val) = 0 := by
      rw [show m + i.val = (m + 1) + j by omega, pow_add, hnil, zero_mul]
    change ((T ^ m * T ^ i.val) v) = _
    rw [← pow_add, hx]
    simp [h]

/-- Each finite coupled block generates its full local matrix algebra. -/
theorem block_generates {T : K →L[ℂ] K} {q : ℕ} (block : IsBlock T q) (hq : 0 < q) :
    StarAlgebra.adjoin ℂ ({T} : Set (K →L[ℂ] K)) = ⊤ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨u,e,hpow,hu,he⟩ := penultimate_rankOne block
  have survives : (T ^ m) e ≠ 0 := by
    rw [hpow, rankOne_apply]
    exact smul_ne_zero (inner_self_ne_zero.mpr he) hu
  apply adjoin_eq_top_of_cyclic_rankOne (cyclic_of_penultimate_ne_zero block survives)
  let S := StarAlgebra.adjoin ℂ ({T} : Set (K →L[ℂ] K))
  have ht : T ∈ S := StarAlgebra.self_mem_adjoin_singleton ℂ T
  have hp : T ^ m ∈ S := S.pow_mem ht m
  have hs : star (T ^ m) ∈ S := star_mem hp
  have h := S.mul_mem hs hp
  rw [hpow, star_eq_adjoint, adjoint_rankOne, ContinuousLinearMap.mul_def, rankOne_comp_rankOne] at h
  have hn : inner ℂ u u ≠ 0 := inner_self_ne_zero.mpr hu
  change rankOne ℂ e e ∈ S.toSubalgebra
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using S.toSubalgebra.smul_mem h ((inner ℂ u u)⁻¹)

end InvariantProjections
