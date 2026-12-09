import InvariantProjections.SignedTower
import InvariantProjections.FastTower
import Minimal.Limit

namespace InvariantProjections
open IspMinimal Polynomial Filter
open scoped Topology
noncomputable section

/-- The extra radius for a block of nilpotency order q bounds the q-th power
of every signed limit. It can be intersected with any positive generation budget. -/
def fastBudget (generation : Tolerance) : Tolerance where
  bound n a := min (generation.bound n a) (((1 / 2 : ℝ) ^ n) ^ a.q / (2 * a.q))
  pos n a := by
    have hq : 0 < a.q := a.one_le_q
    exact lt_min (generation.pos n a) (by positivity)

/-- Every upstream limit compatible with the actual signed tower has
spectral radius zero under the fast budget. -/
theorem signedLimit_spectralRadius {generation : Tolerance} {s : ℕ → Bool}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    {J : ∀ n, ((fastBudget generation).level n).K →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}
    (hT : ((fastBudget generation).signedTower s).IsLimit J T) : spectralRadius ℂ T = 0 := by
  let B := fastBudget generation
  apply spectralRadius_eq_zero_of_power_bounds (d := fun n => (B.level n).q)
    (rate := fun n => (1 / 2 : ℝ) ^ n) (fun n => (B.level n).one_le_q)
    (fun _ => by positivity) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  intro n
  let a := B.level n
  have hpoly := hT.aeval_norm n ((X : ℂ[X]) ^ a.q)
  have hcoeff : ell ((X : ℂ[X]) ^ a.q) = (a.q : ℝ) := by
    simp [ell, support_X_pow]
  have hz : aeval a.T ((X : ℂ[X]) ^ a.q) = 0 := by
    rw [map_pow, aeval_X, a.block.pow_eq_zero]
  change ‖aeval T ((X : ℂ[X]) ^ a.q)‖ ≤ ‖aeval a.T ((X : ℂ[X]) ^ a.q)‖ +
    2 * (ell ((X : ℂ[X]) ^ a.q) * B.radius n a) at hpoly
  rw [hz, norm_zero, zero_add, hcoeff, map_pow, aeval_X] at hpoly
  have hrad := (B.radius_bound n a).trans (min_le_right _ _)
  have hq : 0 < a.q := a.one_le_q
  have hpos : 0 < (2 : ℝ) * a.q := by positivity
  have hrate := (le_div_iff₀ hpos).mp hrad
  exact hpoly.trans (by linarith only [hrate])

/-- For every sign sequence there is a compatible realization of the shared
finite blocks on ℓ² whose limit has spectral radius zero and trivial lattice
of closed invariant subspaces. -/
theorem exists_signed_limit (generation : Tolerance) (s : ℕ → Bool) :
    let tower := (fastBudget generation).signedTower s
    ∃ (J : ∀ n, tower.K n →ₗᵢ[ℂ] IspMinimal.ℓ2) (T : IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2),
      IsEmbed tower.V J ∧ tower.IsLimit J T ∧ spectralRadius ℂ T = 0 ∧
      ∀ M : Submodule ℂ IspMinimal.ℓ2, IsClosed (M : Set IspMinimal.ℓ2) →
        (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  let tower := (fastBudget generation).signedTower s
  let _ : Nontrivial IspMinimal.ℓ2 := by
    refine ⟨⟨lp.single 2 (0 : ℕ) (1 : ℂ), 0, fun h => (one_ne_zero : (1 : ℂ) ≠ 0) ?_⟩⟩
    have h0 := congrArg (fun v : IspMinimal.ℓ2 => v 0) h
    change (lp.single 2 (0 : ℕ) (1 : ℂ) : IspMinimal.ℓ2) 0 = 0 at h0
    rwa [lp.single_apply_self] at h0
  obtain ⟨J, hJ⟩ := exists_embed tower.K tower.V tower.rank_lt
  obtain ⟨T, hT⟩ := tower.exists_limit J hJ
  exact ⟨J,T,hJ,hT,signedLimit_spectralRadius hT,tower.no_invariant_subspace J hJ T hT⟩

end
end InvariantProjections
