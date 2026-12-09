import InvariantProjections.MatrixRepresentation
import InvariantProjections.SignedLimit

namespace InvariantProjections

open IspMinimal Filter
open scoped Topology
noncomputable section

namespace MatrixRepresentation

variable {B : Tolerance} {A : Type*} [CStarAlgebra A] (π : MatrixRepresentation B A)

def stage (n : ℕ) : A := π.map n (B.level n).T

theorem stage_norm (n : ℕ) : ‖π.stage n‖ ≤ 1 := by
  exact (NonUnitalStarAlgHom.norm_apply_le (π.map n) (B.level n).T).trans
    (show ‖(B.level n).T‖ ≤ 1 by linarith [(B.level n).norm_T, (B.level n).τ_pos])

theorem stage_dist (n : ℕ) : dist (π.stage n) (π.stage (n + 1)) ≤ B.radius n (B.level n) := by
  let b := B.step n (B.level n)
  rw [dist_comm, dist_eq_norm]
  change ‖π.map (n + 1) b.T - π.map n (B.level n).T‖ ≤ _
  rw [← π.compatible]
  have h := NonUnitalStarAlgHom.norm_apply_le (π.map (n + 1)) (b.T - lift b.d (B.level n).T)
  rw [map_sub (π.map (n + 1)) b.T (lift b.d (B.level n).T)] at h
  exact h.trans b.near

private theorem radius_geometric (n j : ℕ) : B.radius (n + j) (B.level (n + j)) ≤
    B.radius n (B.level n) * (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := B.radius_half (n + j + 1) (B.level (n + j + 1))
    change B.radius (n + j + 1) (B.level (n + j + 1)) ≤ B.radius (n + j) (B.level (n + j)) / 2 at hh
    rw [← Nat.add_assoc, pow_succ, ← mul_assoc]
    exact hh.trans (by linarith only [ih])

/-- In every compatible representation the common finite matrices converge in
operator norm, with the tail controlled by the actual adaptive radius. -/
theorem exists_norm_limit : ∃ a : A, Tendsto π.stage atTop (𝓝 a) ∧ ‖a‖ ≤ 1 ∧
    ∀ n, ‖a - π.stage n‖ ≤ 2 * B.radius n (B.level n) := by
  have geom (n j : ℕ) : dist (π.stage (n + j)) (π.stage (n + (j + 1))) ≤
      B.radius n (B.level n) * (1 / 2 : ℝ) ^ j :=
    (π.stage_dist (n + j)).trans (radius_geometric n j)
  have c := cauchySeq_of_le_geometric (1 / 2) (B.radius 0 (B.level 0)) (by norm_num)
    (f := π.stage) (by simpa using geom 0)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨a, ha, le_of_tendsto' ha.norm π.stage_norm, fun n => ?_⟩
  have ht : Tendsto (fun j => π.stage (n + j)) atTop (𝓝 a) := by
    simpa only [Function.comp_def, Nat.add_comm n] using ha.comp (tendsto_add_atTop_nat n)
  have bound := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) (B.radius n (B.level n))
    (by norm_num) (geom n) ht
  rw [Nat.add_zero, dist_comm, dist_eq_norm] at bound
  convert bound using 1
  ring

/-- The single norm limit in a CAR realization with the fast budget is quasinilpotent. -/
theorem exists_fast_norm_limit [Nontrivial A] (g : Tolerance)
    (ρ : MatrixRepresentation (fastBudget g) A) : ∃ a : A, Tendsto ρ.stage atTop (𝓝 a) ∧
      ‖a‖ ≤ 1 ∧ spectralRadius ℂ a = 0 ∧
      ∀ n, ‖a - ρ.stage n‖ ≤ 2 * (fastBudget g).radius n ((fastBudget g).level n) := by
  obtain ⟨a,ha,hc,ht⟩ := ρ.exists_norm_limit
  refine ⟨a,ha,hc,?_,ht⟩
  let F := fastBudget g
  apply spectralRadius_eq_zero_of_fast_approx (t := ρ.stage) (d := fun n => (F.level n).q)
    (rate := fun n => (1 / 2 : ℝ) ^ n) hc ρ.stage_norm
  · intro n
    change (ρ.map n (F.level n).T) ^ (F.level n).q = 0
    rw [← map_pow, (F.level n).block.pow_eq_zero, map_zero]
  · exact fun n => (F.level n).one_le_q
  · exact fun _ => by positivity
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro n
    let L := F.level n
    have hq : 0 < L.q := L.one_le_q
    have hpos : 0 < (2 : ℝ) * L.q := by positivity
    have hr := (le_div_iff₀ hpos).mp ((F.radius_bound n L).trans (min_le_right _ _))
    have h := mul_le_mul_of_nonneg_left (ht n) (show 0 ≤ (L.q : ℝ) by positivity)
    change (L.q : ℝ) * ‖a - ρ.stage n‖ ≤ ((1 / 2 : ℝ) ^ n) ^ L.q
    calc
      _ ≤ L.q * (2 * F.radius n L) := h
      _ = F.radius n L * (2 * L.q) := by ring
      _ ≤ _ := hr

/-- If the matrix action agrees with the signed action on its finite spaces,
its norm limit is the transitive signed operator from the tower theorem. -/
theorem isLimit_of_matrix_action {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {s : ℕ → Bool} (ρ : MatrixRepresentation B (H →L[ℂ] H))
    (J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H) (hj : IsEmbed (B.signedTower s).V J)
    (action : ∀ n v, ρ.stage n (J n v) = J n ((B.level n).T v))
    {a : H →L[ℂ] H} (ha : ‖a‖ ≤ 1)
    (tail : ∀ n, ‖a - ρ.stage n‖ ≤ 2 * B.radius n (B.level n)) :
    (B.signedTower s).IsLimit J a := by
  apply (B.signedTower s).isLimit_of_inter J hj a ha
  intro n v
  change ‖a (J n v) - J n ((B.level n).T v)‖ ≤ 2 * B.radius n (B.level n) * ‖v‖
  rw [← action n v]
  exact ((a - ρ.stage n).le_opNorm (J n v)).trans
    (by rw [(J n).norm_map v]; exact mul_le_mul_of_nonneg_right (tail n) (norm_nonneg v))

end MatrixRepresentation
end
end InvariantProjections
