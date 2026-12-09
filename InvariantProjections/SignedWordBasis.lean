import InvariantProjections.SlotBasis
import InvariantProjections.FlipCoordinates
import InvariantProjections.ContinuousFamily

namespace InvariantProjections.Tolerance
open IspMinimal TailBasis
open scoped InnerProductSpace Classical
noncomputable section

variable (B : Tolerance)

/-- Site bases are fixed before the reference signs are chosen. -/
structure Site (n : ℕ) where
  k : ℕ
  k_ge : 2 ≤ k
  j : Fin k
  u : OrthonormalBasis (Bool × Fin k) ℂ (Pw (B.step n (B.level n)).d ℂ)
  endpoint : ∀ s : Bool, u (s,j) =
    signedEmbed ((by decide : 1 ≤ 2).trans (B.step n (B.level n)).hd) s (1 : ℂ)

def site (n : ℕ) : B.Site n := Classical.choice (by
  obtain ⟨k,hk,j,u,hu⟩ := (B.step n (B.level n)).exists_signed_factor_basis
  exact ⟨⟨k,hk,j,u,hu⟩⟩)

abbrev Letters (n : ℕ) := Bool × Fin (B.site n).k
abbrev reference (s : ℕ → Bool) (n : ℕ) : B.Letters n := (s n,(B.site n).j)

/-- The common complementary Hilbert space has countably infinite basis. -/
theorem complementary_word_infinite : Infinite (Word (fun i => (B.site i).j)) := by
  have alt (i : ℕ) : ∃ x : Fin (B.site i).k, x ≠ (B.site i).j := by
    have h := (B.site i).k_ge
    let zero : Fin (B.site i).k := ⟨0,by omega⟩
    let one : Fin (B.site i).k := ⟨1,by omega⟩
    by_cases hj : (B.site i).j = zero
    · exact ⟨one,fun he => (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val (he.trans hj))⟩
    · exact ⟨zero,Ne.symm hj⟩
  choose a ha using alt
  exact infinite_word _ a ha

private def nextWordBasis (n : ℕ) (b : OrthonormalBasis (Prefix B.Letters n) ℂ (B.level n).K) :
    OrthonormalBasis (Prefix B.Letters (n+1)) ℂ (B.level (n+1)).K :=
  (Classical.choose (exists_slot_basis (B.site n).u b)).reindex
    (Fin.snocEquiv (fun i : Fin (n+1) => B.Letters i))

private theorem nextWordBasis_append (n : ℕ) (b : OrthonormalBasis (Prefix B.Letters n) ℂ (B.level n).K)
    (w : Prefix B.Letters n) (l : B.Letters n) :
    B.nextWordBasis n b (append n w l) = slotVector ((B.site n).u l) (b w) := by
  let c := Classical.choose (exists_slot_basis (B.site n).u b)
  let e := Fin.snocEquiv (fun i : Fin (n+1) => B.Letters i)
  exact (c.reindex_apply e (e (l,w))).trans ((congrArg c (e.symm_apply_apply (l,w))).trans
    (Classical.choose_spec (exists_slot_basis (B.site n).u b) l w))

/-- A common full matrix basis at every level, independent of the fiber. -/
def wordBasis (n : ℕ) : OrthonormalBasis (Prefix B.Letters n) ℂ (B.level n).K :=
  Nat.rec (motive := fun n => OrthonormalBasis (Prefix B.Letters n) ℂ (B.level n).K)
    (FiniteDimensional.orthonormalBasisSingleton _ ℂ (Module.finrank_self ℂ) (1 : ℂ) (show ‖(1 : ℂ)‖ = 1 from norm_one))
    (fun m b => B.nextWordBasis m b) n

theorem wordBasis_append (n : ℕ) (w : Prefix B.Letters n) (l : B.Letters n) :
    B.wordBasis (n+1) (append n w l) = slotVector ((B.site n).u l) (B.wordBasis n w) :=
  B.nextWordBasis_append n _ w l

/-- Enlarging an old matrix keeps its entries on equal new site labels and makes
its entries between different labels zero. This holds for every old matrix. -/
theorem inclusion_word_coefficient (n : ℕ) (A : B.Mat n) (w z : Prefix B.Letters n)
    (l t : B.Letters n) :
    ⟪B.wordBasis (n+1) (append n w l), B.inclusion n A (B.wordBasis (n+1) (append n z t))⟫_ℂ =
      if l = t then ⟪B.wordBasis n w,A (B.wordBasis n z)⟫_ℂ else 0 := by
  classical
  rw [B.wordBasis_append,B.wordBasis_append]
  change ⟪slotVector _ _,lift _ A (slotVector _ _)⟫_ℂ = _
  rw [slotVector_lift,slotVector_inner,orthonormal_iff_ite.mp (B.site n).u.orthonormal]
  split <;> simp

/-- A matrix coefficient at any later stage is its old coefficient times the
Kronecker delta on the intervening word. -/
theorem inclusionTo_word_coefficient {n m : ℕ} (hn : n ≤ m) (A : B.Mat n)
    (x y : ∀ i, B.Letters i) :
    ⟪B.wordBasis m (fun i => x i), B.inclusionTo hn A (B.wordBasis m (fun i => y i))⟫_ℂ =
      if (∀ i, n ≤ i → i < m → x i = y i) then
        ⟪B.wordBasis n (fun i => x i),A (B.wordBasis n (fun i => y i))⟫_ℂ else 0 := by
  classical
  induction m, hn using Nat.le_induction with
  | base =>
    rw [B.inclusionTo_self,ite_eq_left (by intro i hi h; omega)]
    rfl
  | succ m hm ih =>
    have snoc (z : ∀ i, B.Letters i) :
        (fun i : Fin (m+1) => z i.val) = append m (fun i => z i.val) (z m) :=
      (Fin.snoc_init_self (q := fun i : Fin (m+1) => z i.val)).symm
    rw [B.inclusionTo_succ hm,StarAlgHom.comp_apply,snoc x,snoc y,
      B.inclusion_word_coefficient,ih]
    by_cases h : x m = y m
    · have ext : (∀ i, n ≤ i → i < m+1 → x i = y i) ↔ (∀ i, n ≤ i → i < m → x i = y i) := by
        constructor
        · intro a i h₁ h₂; exact a i h₁ (by omega)
        · intro a i h₁ h₂
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h₂) with k | rfl
          · exact a i h₁ k
          · exact h
      simp only [ite_eq_left h,ext]
    · have fail : ¬ (∀ i, n ≤ i → i < m+1 → x i = y i) := fun q => h (q m hm (by omega))
      simp only [ite_eq_right h,ite_eq_right fail]

theorem wordBasis_reference (s : ℕ → Bool) (n : ℕ) (w : Prefix B.Letters n) :
    B.wordBasis (n+1) (append n w (B.reference s n)) = (B.signedTower s).V n (B.wordBasis n w) := by
  rw [B.wordBasis_append]
  change slotVector ((B.site n).u (s n,(B.site n).j)) _ = _
  rw [(B.site n).endpoint, slotVector_signed]
  rfl

variable {B} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

include hJ

/-- On the actual signed fiber the basis is the Cartesian product of the binary
tail class and the fixed complementary tail class. Prefix basis vectors at all
levels have their prescribed values in the simultaneous field. -/
theorem exists_split_fiber_basis (s : ℕ → Bool) :
    ∃ u : HilbertBasis (Word s × Word (fun i => (B.site i).j)) ℂ H,
      ∀ n (w : Prefix B.Letters n),
        u (split s (fun i => (B.site i).j) (pad (B.reference s) n w)) =
          signedJ (J := J) s n (B.wordBasis n w) := by
  classical
  let e := split s (fun i => (B.site i).j)
  obtain ⟨b,hb⟩ := exists_basis (B.reference s) (signedJ_embed hJ s) B.wordBasis (B.wordBasis_reference s)
  let f := (b : Word (B.reference s) → H) ∘ e.symm
  have orth : Orthonormal ℂ f := b.orthonormal.comp e.symm e.symm.injective
  have span : ⊤ ≤ (Submodule.span ℂ (Set.range f)).topologicalClosure := by
    simpa [f,Set.range_comp,e.symm.surjective.range_eq] using b.dense_span.ge
  refine ⟨HilbertBasis.mk orth span,fun n w => ?_⟩
  rw [HilbertBasis.coe_mk]
  exact (congrArg b (e.symm_apply_apply _)).trans (hb n w)

end
end InvariantProjections.Tolerance
