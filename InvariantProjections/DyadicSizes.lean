import InvariantProjections.SignedTower

namespace InvariantProjections.Tolerance
open IspMinimal

noncomputable section
variable (B : Tolerance)

/-- Cumulative number of binary tensor sites after each grouped amplification. -/
def binaryDepth : ℕ → ℕ
  | 0 => 0
  | n+1 => binaryDepth n + (B.step n (B.level n)).k

theorem finrank_eq_pow_binaryDepth (n : ℕ) : Module.finrank ℂ (B.level n).K = 2 ^ B.binaryDepth n := by
  induction n with
  | zero => exact (Module.finrank_self ℂ).trans (by simp [binaryDepth])
  | succ n ih =>
    change Module.finrank ℂ (Pw (B.step n (B.level n)).d (B.level n).K) = _
    rw [finrank_Pw,ih,(B.step n (B.level n)).slots,binaryDepth,pow_add]

theorem linear_growth_binaryDepth (n : ℕ) : 2*n ≤ B.binaryDepth n := by
  induction n with
  | zero => simp [binaryDepth]
  | succ n ih =>
    rw [binaryDepth]
    have h := (B.step n (B.level n)).exponent_ge
    omega

theorem strictMono_binaryDepth : StrictMono B.binaryDepth := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [binaryDepth]
  have h := (B.step n (B.level n)).exponent_ge
  omega

/-- Every stage of the ordinary binary tensor tower is reached or passed
by the explicitly grouped matrix sizes. -/
theorem binaryDepth_cofinal (m : ℕ) : ∃ n, m ≤ B.binaryDepth n :=
  ⟨m,le_trans (by omega) (B.linear_growth_binaryDepth m)⟩

end
end InvariantProjections.Tolerance
