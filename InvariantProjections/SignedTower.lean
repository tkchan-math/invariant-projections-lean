/-
The recursive estimates and the verification of the tower fields adapt
Minimal/Construction.lean. Copyright (c) 2026 Anthropic, PBC.
Released under the Apache License, Version 2.0. SPDX-License-Identifier: Apache-2.0
Here the blocks are shared across all signs, have dyadic multiplicities,
and allow an additional positive tolerance at each stage.
-/
import InvariantProjections.DyadicStep
import InvariantProjections.SignedSlots
import Minimal.Construction

namespace InvariantProjections
open IspMinimal Polynomial Module
open scoped InnerProductSpace
noncomputable section

/-- Retain the slot coordinates and the full operator-norm estimate at every step. -/
structure DyadicBlock (a : Level) (τ : ℝ) where
  d : ℕ
  k : ℕ
  slots : d + 1 = 2 ^ k
  exponent_ge : 2 ≤ k
  hd : 2 ≤ d
  T : Pw d a.K →L[ℂ] Pw d a.K
  μ : ℝ
  μ_pos : 0 < μ
  block : IsBlock T (a.q * (d + 1))
  near : ‖T - lift d a.T‖ ≤ τ
  contraction : ‖T‖ ≤ 1
  reach : ∀ v w : Pw d a.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus d a.K v‖ →
    1 / 2 ≤ ‖Vplus d a.K w‖ → ∃ A ∈ I1 T, μ ≤ (⟪w, A v⟫_ℂ).re
  split : ∀ Ap Am : a.K →L[ℂ] a.K, Ap ∈ I1 a.T → Am ∈ I1 a.T →
    ∃ G ∈ I1 T, ‖G - sepOp d Ap Am‖ ≤ 24 * Lconst a.T * τ

/-- A positive extra tolerance can enforce both the nilpotency and the generation budgets. -/
structure Tolerance where
  bound : ℕ → Level → ℝ
  pos : ∀ n a, 0 < bound n a

namespace Tolerance
variable (B : Tolerance)

def radius (n : ℕ) (a : Level) : ℝ :=
  min (B.bound n a) (min (a.τ / 2) ((1 / 2) ^ (n + 3) * a.μmin / (24 * Lconst a.T)))

theorem radius_pos (n : ℕ) (a : Level) : 0 < B.radius n a := by
  have hL := one_le_Lconst a.T
  have hμ := a.μmin_pos
  have hτ := a.τ_pos
  exact lt_min (B.pos ..) (lt_min (by positivity) (by positivity))

theorem radius_half (n : ℕ) (a : Level) : B.radius n a ≤ a.τ / 2 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem radius_bound (n : ℕ) (a : Level) : B.radius n a ≤ B.bound n a := min_le_left _ _

theorem radius_gamma (n : ℕ) (a : Level) :
    24 * Lconst a.T * B.radius n a ≤ (1 / 2) ^ (n + 3) * a.μmin := by
  have hL := one_le_Lconst a.T
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  exact (min_le_right _ _).trans (min_le_right _ _)

def step (n : ℕ) (a : Level) : DyadicBlock a (B.radius n a) := Classical.choice <| by
  obtain ⟨d,k,hk,hk',hd,T,μ,hμ,ht,ha,hc,hr,hs⟩ := dyadic_step a.T a.q a.block
    a.one_le_q (B.radius n a) (B.radius_pos ..) (by linarith [B.radius_half n a, a.norm_T, a.τ_pos])
  exact ⟨⟨d,k,hk,hk',hd,T,μ,hμ,ht,ha,hc,hr,hs⟩⟩

abbrev next (n : ℕ) (a : Level) : Level :=
  let b := B.step n a
  { K := Pw b.d a.K, T := b.T, q := a.q * (b.d + 1), one_le_q := by nlinarith [a.one_le_q]
    block := b.block, τ := B.radius n a, μ := b.μ, μmin := min a.μmin b.μ
    τ_pos := B.radius_pos .., μ_pos := b.μ_pos, μmin_pos := lt_min a.μmin_pos b.μ_pos
    μmin_le := min_le_right _ _
    norm_T := by
      have h := norm_le_norm_add_norm_sub' b.T (lift b.d a.T)
      have hl := norm_lift_le (d := b.d) a.T
      linarith [b.near, B.radius_half n a, a.norm_T] }

/-- A sign changes only the embedding and the last endpoint extraction. -/
def link (n : ℕ) (a : Level) (s : Bool) : Link n a (B.next n a) := by
  let b := B.step n a
  have hd : 1 ≤ b.d := by have := b.hd; omega
  refine ⟨signedEmbed hd s, Vminus b.d a.K, signedPlus b.d s, B.radius_half ..,
    B.radius_gamma .., rfl, ?_, ?_, minus_signedEmbed hd s, plus_signedEmbed hd s,
    ?_, ?_, ?_, ?_⟩
  · intro v
    change ‖b.T (signedEmbed hd s v) - signedEmbed hd s (a.T v)‖ ≤ B.radius n a * ‖v‖
    rw [← lift_signedEmbed, ← sub_apply]
    exact ((b.T - lift b.d a.T).le_opNorm _).trans
      (by simpa using mul_le_mul_of_nonneg_right b.near (norm_nonneg (signedEmbed hd s v)))
  · intro p
    have h₁ := norm_le_norm_add_norm_sub' (aeval b.T p) (aeval (lift b.d a.T) p)
    have h₂ := norm_aeval_sub_le b.T (lift b.d a.T) b.contraction
      ((norm_lift_le _).trans (show ‖a.T‖ ≤ 1 by linarith [a.norm_T, a.τ_pos])) p
    have h₃ : ‖aeval (lift b.d a.T) p‖ ≤ ‖aeval a.T p‖ := by
      rw [aeval_lift]; exact norm_lift_le _
    change ‖aeval b.T p‖ ≤ ‖aeval a.T p‖ + ell p * B.radius n a
    linarith [mul_le_mul_of_nonneg_left b.near (ell_nonneg p)]
  · intro v
    rw [signedPlus_norm (d := b.d) s v]
    exact pyth_V hd v
  · intro v w hv hw h₀ h₁
    exact b.reach _ _ hv hw h₀ (by rwa [signedPlus_norm (d := b.d) s w] at h₁)
  · intro Ap Am hp hm
    obtain ⟨G, hG, hn⟩ := b.split Ap Am hp hm
    refine ⟨G, hG, fun v w => ?_⟩
    change ‖⟪w, G v⟫_ℂ - (⟪signedPlus b.d s w, Ap (signedPlus b.d s v)⟫_ℂ +
      ⟪Vminus b.d a.K w, Am (Vminus b.d a.K v)⟫_ℂ) / 2‖ ≤ _
    rw [signedPlus_pair (d := b.d) s Ap v w, ← inner_sepOp_V hd, ← inner_sub_right, ← sub_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    have h₁ := (G - sepOp b.d Ap Am).le_opNorm v
    have h₂ := mul_le_mul_of_nonneg_right hn (norm_nonneg v)
    change ‖w‖ * ‖(G - sepOp b.d Ap Am) v‖ ≤ 24 * Lconst a.T * B.radius n a * ‖v‖ * ‖w‖
    rw [mul_comm ‖w‖]
    exact mul_le_mul_of_nonneg_right (h₁.trans h₂) (norm_nonneg w)
  · change finrank ℂ a.K < finrank ℂ (Pw b.d a.K)
    rw [finrank_Pw, a.block.finrank_eq]
    nlinarith [a.one_le_q]

def level (n : ℕ) : Level := Nat.rec baseLevel (fun i a => B.next i a) n

private theorem min_le_earlier (k n : ℕ) (h : k ≤ n) : (B.level n).μmin ≤ (B.level k).μ := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp h
    exact (B.level 0).μmin_le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · exact (min_le_left _ _).trans (ih (Nat.lt_succ_iff.mp hlt))
    · exact (B.level _).μmin_le

/-- A single sequence of dyadic operators gives a tower for every sequence of signs. -/
def signedTower (s : ℕ → Bool) : Tower where
  K := fun n => (B.level n).K
  T := fun n => (B.level n).T
  V := fun n => (B.link n (B.level n) (s n)).V
  Vm := fun n => (B.link n (B.level n) (s n)).Vm
  Vp := fun n => (B.link n (B.level n) (s n)).Vp
  τ := fun n => (B.level n).τ
  μ := fun n => (B.level n).μ
  τ_pos := fun n => (B.level n).τ_pos
  μ_pos := fun n => (B.level n).μ_pos
  τ_zero := rfl
  μ_zero := rfl
  τ_half := fun n => B.radius_half n (B.level n)
  γ_le := fun n k hk => (B.radius_gamma n (B.level n)).trans
    (mul_le_mul_of_nonneg_left (B.min_le_earlier k n hk) (by positivity))
  norm_T := fun n => by
    change ‖(B.level n).T‖ + B.radius n (B.level n) ≤ 1
    linarith [(B.level n).norm_T, (B.level n).τ_pos, B.radius_half n (B.level n)]
  inter := fun n => (B.link n (B.level n) (s n)).inter
  aeval_le := fun n => (B.link n (B.level n) (s n)).aeval_le
  Vm_V := fun n => (B.link n (B.level n) (s n)).Vm_V
  Vp_V := fun n => (B.link n (B.level n) (s n)).Vp_V
  pyth := fun n => (B.link n (B.level n) (s n)).pyth
  reach := fun n => (B.link n (B.level n) (s n)).reach
  split := fun n => (B.link n (B.level n) (s n)).split
  rank_lt := fun n => (B.link n (B.level n) (s n)).rank_lt

end Tolerance
end
end InvariantProjections
