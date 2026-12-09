import InvariantProjections.BinaryCoordinates
import InvariantProjections.SignedTower

namespace InvariantProjections
open IspMinimal
open scoped InnerProductSpace

/-- At every dyadic construction step, the actual signed reference vectors
are opposite binary labels with one common complementary label. The
complementary matrix multiplicity is at least two. -/
theorem DyadicBlock.exists_signed_factor_basis {a : Level} {τ : ℝ} (b : DyadicBlock a τ) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ (j : Fin k) (u : OrthonormalBasis (Bool × Fin k) ℂ (Pw b.d ℂ)),
      ∀ s : Bool, u (s,j) = signedEmbed ((by decide : 1 ≤ 2).trans b.hd) s (1 : ℂ) := by
  have hpos : 0 < b.k := by have := b.exponent_ge; omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hmpos : 0 < m := by have := b.exponent_ge; omega
  have hk : 2 ≤ 2^m := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    have : 0 < 2^n := by positivity
    rw [pow_succ]; omega
  let j : Fin (2^m) := ⟨0,by positivity⟩
  have hd : 1 ≤ b.d := (by decide : 1 ≤ 2).trans b.hd
  have dim : Module.finrank ℂ (Pw b.d ℂ) = 2*(2^m) := by
    rw [finrank_Pw,Module.finrank_self,one_mul,b.slots,hm,pow_succ']
  obtain ⟨u,hu⟩ := exists_binary_site_basis dim j (signedEmbed_pair_orthonormal hd (1 : ℂ) norm_one)
  exact ⟨2^m,hk,j,u,hu⟩

end InvariantProjections
