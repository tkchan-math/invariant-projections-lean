import InvariantProjections.FairPrefixTrace
import InvariantProjections.TailMatrixAction

namespace InvariantProjections.Tolerance
open InnerProductSpace TailBasis
open scoped Classical InnerProductSpace
noncomputable section

variable (B : Tolerance)

/-- The finite projection which keeps every binary word and fixes the
complementary prefix to the chosen reference. -/
abbrev referencePrefix (n : ℕ) : B.Mat n := B.auxUnit n (B.auxReference n) (B.auxReference n)

theorem referencePrefix_word (n : ℕ) (w : Prefix B.Letters n) :
    B.referencePrefix n (B.wordBasis n w) =
      if (fun i => (w i).2) = B.auxReference n then B.wordBasis n w else 0 := by
  rw [referencePrefix,B.auxUnit_word]
  by_cases h : (fun i => (w i).2) = B.auxReference n
  · rw [ite_eq_left h,ite_eq_left h]
    exact congrArg (B.wordBasis n) (funext fun i => Prod.ext rfl (congrFun h i).symm)
  · rw [ite_eq_right h,ite_eq_right h]

theorem referencePrefix_selfAdjoint (n : ℕ) : IsSelfAdjoint (B.referencePrefix n) := by
  rw [show B.referencePrefix n = _ from B.auxReferenceProjection_eq_sum n]
  simp [IsSelfAdjoint,ContinuousLinearMap.star_eq_adjoint]

/-- Every longer reference projection has range in the earlier reference
projection, carried through the actual finite matrix inclusions. -/
theorem referencePrefix_nested {n m : ℕ} (hn : n ≤ m) :
    B.inclusionTo hn (B.referencePrefix n) * B.referencePrefix m = B.referencePrefix m := by
  apply ContinuousLinearMap.coe_injective
  apply (B.wordBasis m).toBasis.ext
  intro w
  change B.inclusionTo hn (B.referencePrefix n) (B.referencePrefix m (B.wordBasis m w)) =
    B.referencePrefix m (B.wordBasis m w)
  rw [B.referencePrefix_word]
  split
  next fixed =>
    apply (B.wordBasis m).repr.injective
    apply PiLp.ext
    intro z
    rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply]
    let r := B.reference (fun _ => false)
    let x := (pad r m z).val
    let y := (pad r m w).val
    have xcut : (fun i : Fin m => x i) = z := restrict_pad r m z
    have ycut : (fun i : Fin m => y i) = w := restrict_pad r m w
    have yn : (fun i : Fin n => (y i).2) = B.auxReference n := by
      funext i
      let j : Fin m := ⟨i,lt_of_lt_of_le i.isLt hn⟩
      exact (congrArg Prod.snd (congrFun ycut j)).trans (congrFun fixed j)
    have coeff := B.inclusionTo_word_coefficient hn (B.referencePrefix n) x y
    rw [xcut,ycut,B.referencePrefix_word,ite_eq_left yn] at coeff
    rw [coeff,orthonormal_iff_ite.mp (B.wordBasis n).orthonormal,
      orthonormal_iff_ite.mp (B.wordBasis m).orthonormal]
    have eq : (∀ i, n ≤ i → i < m → x i = y i) ∧
        (fun i : Fin n => x i) = (fun i : Fin n => y i) ↔ z = w := by
      constructor
      · rintro ⟨tail,head⟩
        rw [← xcut,← ycut]
        funext i
        by_cases hi : i.val < n
        · exact congrFun head ⟨i,hi⟩
        · exact tail i (Nat.le_of_not_lt hi) i.isLt
      · rintro rfl
        exact ⟨fun _ _ _ => rfl,rfl⟩
    by_cases tail : ∀ i, n ≤ i → i < m → x i = y i
    · rw [ite_eq_left tail]
      exact if_congr ((and_iff_right tail).symm.trans eq) rfl rfl
    · rw [ite_eq_right tail,ite_eq_right (fun h => tail (eq.mpr h).1)]
  next => exact map_zero _

end
end InvariantProjections.Tolerance
