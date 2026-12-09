import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic

namespace InvariantProjections

open Polynomial

/-- An interior multiplier list can be extended to a dyadic slot count
(including the two endpoints) without changing its multiplier polynomial.
The old multipliers are retained in their original order. -/
theorem dyadic_padding (interior : List ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (small : ∀ z ∈ interior, ‖z‖ ≤ τ) :
    ∃ (padded : List ℂ) (k : ℕ), interior <+: padded ∧ 2 ≤ k ∧
      padded.length + 2 = 2 ^ k ∧ (∀ z ∈ padded, ‖z‖ ≤ τ) ∧
      (padded.map (fun z => (1 - C z * X : ℂ[X]))).prod =
        (interior.map (fun z => (1 - C z * X : ℂ[X]))).prod := by
  let k := interior.length + 2
  let extra := 2 ^ k - k
  refine ⟨interior ++ List.replicate extra 0, k, ⟨_, rfl⟩, by dsimp [k]; omega, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    have hk := k.lt_two_pow_self
    dsimp [extra, k] at *
    omega
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact small z hz
    · obtain rfl := (List.mem_replicate.mp hz).2
      simpa using hτ
  · simp

end InvariantProjections
