import Mathlib.Analysis.Normed.Algebra.GelfandFormula

namespace InvariantProjections

open Filter
open scoped Topology

/-- The power map on contractions has Lipschitz constant at most n,
also when the contractions do not commute. -/
theorem norm_pow_sub_pow_le {A : Type*} [NormedRing A] [NormOneClass A]
    {a b : A} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : ‖b ^ n‖ ≤ 1 :=
      (norm_pow_le b n).trans (pow_le_one₀ (norm_nonneg _) hb)
    have heq : a ^ (n + 1) - b ^ (n + 1) =
        (a ^ n - b ^ n) * a + b ^ n * (a - b) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
    calc
      _ ≤ ‖a ^ n - b ^ n‖ * ‖a‖ + ‖b ^ n‖ * ‖a - b‖ := by
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖a ^ n - b ^ n‖ * 1 + 1 * ‖a - b‖ :=
        add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
      _ ≤ _ := by simpa [Nat.cast_succ, add_mul] using add_le_add_right ih ‖a - b‖

/-- Small normalized powers along any family of positive orders suffice.
The orders themselves need not be strictly increasing. -/
theorem spectralRadius_eq_zero_of_power_bounds {A : Type*}
    [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {a : A} {d : ℕ → ℕ} {rate : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hr : ∀ n, 0 ≤ rate n) (hlim : Tendsto rate atTop (𝓝 0))
    (powers : ∀ n, ‖a ^ d n‖ ≤ rate n ^ d n) : spectralRadius ℂ a = 0 := by
  have bound (n : ℕ) : spectralRadius ℂ a ≤ ENNReal.ofReal (rate n) := by
    have h := powers n
    have hn : (d n : ℝ) ≠ 0 := by exact_mod_cast (hd n).ne'
    have hroot := Real.rpow_le_rpow (norm_nonneg _) h (by positivity : 0 ≤ 1 / (d n : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hr n), mul_one_div_cancel hn, Real.rpow_one] at hroot
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hd n).ne'
    have hspec := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ a k
    rw [hk, Nat.cast_succ] at hroot
    have hm := ENNReal.ofReal_le_ofReal hroot
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)] at hm
    apply le_trans _ hm
    simpa [enorm] using hspec
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hlim) bound) bot_le

/-- A fast approximation by nilpotents forces spectral radius zero. The rate is
stated on the scale of the nilpotency order, as needed in the tower construction. -/
theorem spectralRadius_eq_zero_of_fast_approx {A : Type*}
    [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {a : A} {t : ℕ → A} {d : ℕ → ℕ} {rate : ℕ → ℝ}
    (ha : ‖a‖ ≤ 1) (ht : ∀ n, ‖t n‖ ≤ 1) (hnil : ∀ n, t n ^ d n = 0)
    (hd : ∀ n, 0 < d n) (hr : ∀ n, 0 ≤ rate n) (hlim : Tendsto rate atTop (𝓝 0))
    (hfast : ∀ n, (d n : ℝ) * ‖a - t n‖ ≤ rate n ^ d n) :
    spectralRadius ℂ a = 0 := by
  apply spectralRadius_eq_zero_of_power_bounds hd hr hlim
  intro n
  simpa only [hnil, sub_zero] using
    (norm_pow_sub_pow_le ha (ht n) (d n)).trans (hfast n)

end InvariantProjections
