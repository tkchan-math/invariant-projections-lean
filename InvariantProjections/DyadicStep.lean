/-
The finite-step argument below adapts Minimal/Lemma2.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under the Apache License, Version 2.0. SPDX-License-Identifier: Apache-2.0
The modification prescribes dyadic multiplicity before constructing the coupling.
-/
import Minimal.Lemma2

open Polynomial Module IspMinimal
open scoped InnerProductSpace

namespace InvariantProjections

private def Multipliers (q d : ℕ) (r : ℝ) : Prop :=
  ∃ u : Fin (d + 1) → ℂ, u 0 = -1 ∧ u (Fin.last d) = 1 ∧
    (∀ t, t ≠ 0 → t ≠ Fin.last d → ‖u t‖ ≤ r) ∧
    (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1

/-- Insert a zero immediately before the right endpoint, as in the manuscript. -/
private theorem pad_one {q d : ℕ} {r : ℝ} (hd : 1 ≤ d) (hr : 0 ≤ r)
    (h : Multipliers q d r) : Multipliers q (d + 1) r := by
  obtain ⟨u, h₀, h₁, hsmall, hprod⟩ := h
  cases d with
  | zero => omega
  | succ k =>
    let initialSlots : Fin (k + 1) → ℂ := fun i => u i.castSucc
    let extended : Fin (k + 2) → ℂ := Fin.snoc initialSlots 0
    let v : Fin (k + 3) → ℂ := Fin.snoc extended (u (Fin.last (k + 1)))
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · change v ((0 : Fin (k + 1)).castSucc.castSucc) = -1
      simpa [v, extended, initialSlots] using h₀
    · simpa only [v, Fin.snoc_last] using h₁
    · intro i
      refine Fin.lastCases (fun _ hl => (hl rfl).elim) (fun j => ?_) i
      refine Fin.lastCases ?_ (fun l => ?_) j
      · intro _ _
        simpa only [v, extended, Fin.snoc_castSucc, Fin.snoc_last, norm_zero] using hr
      · intro hzero _
        rw [show v l.castSucc.castSucc = u l.castSucc by simp only [v, extended, Fin.snoc_castSucc, initialSlots]]
        apply hsmall _ _ (Fin.castSucc_ne_last l)
        intro hz
        exact hzero (congrArg Fin.castSucc hz)
    · rw [Fin.prod_univ_castSucc] at hprod ⊢
      simp only [v, Fin.snoc_last, Fin.snoc_castSucc]
      rw [Fin.prod_univ_castSucc (fun i : Fin (k + 2) => (1 - C (extended i) * X : ℂ[X]))]
      simpa only [extended, Fin.snoc_castSucc, Fin.snoc_last, initialSlots,
        map_zero, zero_mul, sub_zero, mul_one] using hprod

private theorem dyadic_multipliers (q : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ d k : ℕ, d + 1 = 2 ^ k ∧ 2 ≤ k ∧ 2 * q ≤ d ∧ 1 ≤ d ∧ Multipliers q d r := by
  obtain ⟨d, hq, hd, h⟩ := exists_multipliers q r hr
  let k := d + 1
  let D := 2 ^ k
  have hD : d + 1 < D := k.lt_two_pow_self
  have hall (n : ℕ) (hn : d ≤ n) : Multipliers q n r := by
    induction n, hn using Nat.le_induction with
    | base => exact h
    | succ m hm ih => exact pad_one (by omega) hr.le ih
  refine ⟨D - 1, k, by omega, by dsimp [k]; omega, by omega, by omega, hall _ (by omega)⟩

private theorem step_eps {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : E →L[ℂ] E)
    {σ : ℝ} (hσ : 0 < σ) : ∃ ε : ℂ, ε ≠ 0 ∧ ‖ε • R‖ ≤ σ := by
  have hR : 0 < ‖R‖ + 1 := by positivity
  have he : 0 < σ / (‖R‖ + 1) := div_pos hσ hR
  refine ⟨((σ / (‖R‖ + 1) : ℝ) : ℂ), Complex.ofReal_ne_zero.2 he.ne', ?_⟩
  refine (ContinuousLinearMap.opNorm_smul_le _ R).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg he.le, div_mul_eq_mul_div, div_le_iff₀ hR]
  nlinarith [norm_nonneg R]

/-- A coupled cyclic nilpotent block with dyadic slot count, Reach and Split. -/
theorem dyadic_step {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (t : K →L[ℂ] K) (q : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q) (τ : ℝ) (hτ : 0 < τ)
    (hn : ‖t‖ + τ ≤ 1) :
    ∃ d k : ℕ, d + 1 = 2 ^ k ∧ 2 ≤ k ∧ 2 ≤ d ∧ ∃ (S : Pw d K →L[ℂ] Pw d K) (μ : ℝ), 0 < μ ∧
      IsBlock S (q * (d + 1)) ∧
      -- (a)
      ‖S - lift d t‖ ≤ τ ∧ ‖S‖ ≤ 1 ∧
      -- (b) Reach
      (∀ v w : Pw d K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus d K v‖ → 1 / 2 ≤ ‖Vplus d K w‖ →
        ∃ A ∈ I1 S, μ ≤ (⟪w, A v⟫_ℂ).re) ∧
      -- (c) Split
      (∀ Ap Am : K →L[ℂ] K, Ap ∈ I1 t → Am ∈ I1 t →
        ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * Lconst t * τ) := by
  have ht1 : ‖t‖ ≤ 1 := by linarith [norm_nonneg t]
  have hτ1 : τ ≤ 1 := by linarith [norm_nonneg t]
  obtain ⟨d, k, hdyad, hk, hd, hd1, u, hu0, hul, hur, hu⟩ := dyadic_multipliers q τ hτ
  have hη0 : ((τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have hη : ‖((τ : ℝ) : ℂ)‖ ≤ τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  obtain ⟨R, hR⟩ := exists_S t q ht hq u hu (τ : ℂ) hη0
  obtain ⟨ε, hε0, hε⟩ := step_eps R hτ
  obtain ⟨hblock, hpow⟩ := hR ε hε0
  set S := lift d t + ε • R with hSdef
  have hsub : S - lift d t = ε • R := by rw [hSdef, add_sub_cancel_left]
  have ha : ‖S - lift d t‖ ≤ τ := by rw [hsub]; exact hε
  have hS1 : ‖S‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' S (lift d t)
    have := norm_lift_le (d := d) t
    linarith
  -- (b): qualitative statement, then compactness
  have hqual : ∀ ξ ζ : Pw d K, Vminus d K ξ ≠ 0 → Vplus d K ζ ≠ 0 →
      ∃ A ∈ Alg2 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
    intro ξ ζ hξ hζ
    refine qual_reach t q ht.pow_eq_zero hq hd u (τ : ℂ) ε S hblock hpow ξ ζ ?_ ?_
    · intro h; exact hξ (by rw [Vminus_apply, h, smul_zero])
    · intro h; exact hζ (by rw [Vplus_apply, h, smul_zero])
  obtain ⟨μ, hμ, hreach⟩ := reach_of_qual S (Vminus d K) (Vplus d K) hqual
  refine ⟨d, k, hdyad, hk, by omega, S, μ, hμ, hblock, ha, hS1, hreach, fun Ap Am hAp hAm => ?_⟩
  exact split hd1 t ht1 u hu0 hul τ hτ1 hur (τ : ℂ) hη S ha hS1 hq hε0 hpow (Lconst t)
    (Lconst_spec t) Ap Am hAp hAm

end InvariantProjections
