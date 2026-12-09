import InvariantProjections.SignedWordBasis

namespace InvariantProjections.Tolerance

open IspMinimal TailBasis
open scoped InnerProductSpace Classical BoundedContinuousFunction

noncomputable section
variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

theorem sectionHom_later {n m : ℕ} (hn : n ≤ m) (A : B.Mat n) (s : ℕ → Bool) :
    sectionHom hJ m (B.inclusionTo hn A) s = sectionHom hJ n A s := by
  induction m, hn using Nat.le_induction with
  | base => rw [B.inclusionTo_self]; rfl
  | succ m hm ih =>
    rw [B.inclusionTo_succ hm,StarAlgHom.comp_apply]
    exact (congrArg (fun f : (ℕ → Bool) →ᵇ (H →L[ℂ] H) => f s) ((sectionRepresentation hJ).compatible m (B.inclusionTo hm A))).trans ih

/-- In a signed fiber an arbitrary prefix matrix has its original entry if the
two configurations agree after the prefix, and has zero entry otherwise. -/
theorem exists_tail_matrix_coordinates (s : ℕ → Bool) :
    ∃ u : HilbertBasis (Word (B.reference s)) ℂ H,
      (∀ n w, u (pad (B.reference s) n w) = signedJ (J := J) s n (B.wordBasis n w)) ∧
      ∀ n (A : B.Mat n) (x y : Word (B.reference s)),
        ⟪u x,sectionHom hJ n A s (u y)⟫_ℂ =
          if (∀ i ≥ n, x.val i = y.val i) then
            ⟪B.wordBasis n (restrict _ n x),A (B.wordBasis n (restrict _ n y))⟫_ℂ else 0 := by
  classical
  obtain ⟨u,hu⟩ := exists_basis (B.reference s) (signedJ_embed hJ s) B.wordBasis (B.wordBasis_reference s)
  refine ⟨u,hu,fun n A x y => ?_⟩
  obtain ⟨a,ha⟩ := x.property
  obtain ⟨b,hb⟩ := y.property
  let m := max n (max a b)
  have hn : n ≤ m := le_max_left ..
  have ham : a ≤ m := le_trans (le_max_left ..) (le_max_right ..)
  have hbm : b ≤ m := le_trans (le_max_right ..) (le_max_right ..)
  have atLevel (z : Word (B.reference s)) (hz : ∀ i ≥ m, z.val i = B.reference s i) :
      u z = signedJ (J := J) s m (B.wordBasis m (restrict _ m z)) := by
    have he : pad (B.reference s) m (restrict _ m z) = z := by
      apply Subtype.ext
      funext i
      by_cases hi : i < m
      · simp [pad,restrict,hi]
      · exact (dite_eq_right hi).trans (hz i (Nat.le_of_not_lt hi)).symm
    exact (congrArg u he.symm).trans (hu m _)
  have cond : (∀ i, n ≤ i → i < m → x.val i = y.val i) ↔ (∀ i ≥ n, x.val i = y.val i) := by
    constructor
    · intro h i hi
      by_cases him : i < m
      · exact h i hi him
      · exact (ha i (le_trans ham (Nat.le_of_not_lt him))).trans
          (hb i (le_trans hbm (Nat.le_of_not_lt him))).symm
    · exact fun h i hi _ => h i hi
  rw [atLevel x (fun i hi => ha i (ham.trans hi)),atLevel y (fun i hi => hb i (hbm.trans hi)),
    ← sectionHom_later hJ hn A s,sectionHom_action,(signedJ (J := J) s m).inner_map_map]
  exact (B.inclusionTo_word_coefficient hn A x.val y.val).trans (if_congr cond rfl rfl)

end
end InvariantProjections.Tolerance
