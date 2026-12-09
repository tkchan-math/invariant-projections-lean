/-
The compression and pointwise limit argument adapts Minimal/Limit.lean.
Copyright (c) 2026 Anthropic, PBC. Released under Apache-2.0.
The exact intertwining hypothesis gives agreement and uniqueness on the dense union.
-/
import Minimal.Limit

namespace InvariantProjections

open IspMinimal Filter
open scoped Topology

variable {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, CompleteSpace (K n)] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)} {J : ∀ n, K n →ₗᵢ[ℂ] H}

/-- Exactly compatible operators of uniformly bounded norm on the finite
spaces extend uniquely to the completed Hilbert space. -/
theorem existsUnique_extension (hJ : IsEmbed V J) (A : ∀ n, K n →L[ℂ] K n)
    (C : ℝ) (hC : 0 ≤ C) (bound : ∀ n, ‖A n‖ ≤ C)
    (inter : ∀ n v, A (n + 1) (V n v) = V n (A n v)) :
    ∃! T : H →L[ℂ] H, ‖T‖ ≤ C ∧ ∀ n v, T (J n v) = J n (A n v) := by
  let F (m : ℕ) := (J m).toContinuousLinearMap ∘L A m ∘L adj (J m)
  have normF (m : ℕ) (x : H) : ‖F m x‖ ≤ C * ‖x‖ := by
    change ‖J m (A m (adj (J m) x))‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact ((A m).le_of_opNorm_le (bound m) _).trans
      (mul_le_mul_of_nonneg_left (norm_adj_le _ _) hC)
  have up (n m : ℕ) (hm : n ≤ m) (v : K n) :
      ∃ w : K m, J m w = J n v ∧ J m (A m w) = J n (A n v) := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨v,rfl,rfl⟩
    | succ j hj ih =>
      obtain ⟨w,hw,ha⟩ := ih
      exact ⟨V j w, (hJ.comp _ _).trans hw, by rw [inter, hJ.comp, ha]⟩
  have stable (n m : ℕ) (hm : n ≤ m) (v : K n) : F m (J n v) = J n (A n v) := by
    obtain ⟨w, hw, ha⟩ := up n m hm v
    rw [← hw]
    change J m (A m (adj (J m) (J m w))) = _
    rwa [adj_J]
  have cauchy (x : H) : CauchySeq (fun m => F m x) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have pos : 0 < 3 * (C + 1) := by linarith
    obtain ⟨N,hN⟩ := hJ.dense x (ε / (3 * (C + 1))) (div_pos hε pos)
    obtain ⟨v,hv⟩ := hN N le_rfl
    have small := (le_div_iff₀ pos).mp hv
    refine ⟨N,fun m hm => ?_⟩
    have eqn : F m x - F N x = F m (x - J N v) - F N (x - J N v) := by
      rw [map_sub,map_sub,stable N m hm,stable N N le_rfl]
      abel
    rw [dist_eq_norm,eqn]
    have h := (norm_sub_le _ _).trans (add_le_add (normF m (x - J N v)) (normF N (x - J N v)))
    nlinarith only [h,small,hε,norm_nonneg (x - J N v),mul_nonneg hC (norm_nonneg (x - J N v))]
  choose f hf using fun x => cauchySeq_tendsto_of_complete (cauchy x)
  let L : H →ₗ[ℂ] H := {
    toFun := f
    map_add' := fun x y => tendsto_nhds_unique (hf _) (by simpa only [map_add] using (hf x).add (hf y))
    map_smul' := fun a x => tendsto_nhds_unique (hf _) (by simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul a) }
  have hL (x : H) : ‖L x‖ ≤ C * ‖x‖ := le_of_tendsto' (hf x).norm (normF · x)
  have localEq (n : ℕ) (v : K n) : f (J n v) = J n (A n v) := by
    apply tendsto_nhds_unique (hf _)
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m hm => (stable n m hm v).symm)
  refine ⟨L.mkContinuous C hL, ⟨L.mkContinuous_norm_le hC hL, localEq⟩, ?_⟩
  intro S hS
  have hd : Dense (⋃ n, Set.range (J n)) := by
    intro x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := hJ.dense x (ε / 2) (by linarith)
    obtain ⟨v,hv⟩ := hn n le_rfl
    exact ⟨J n v, Set.mem_iUnion.mpr ⟨n,v,rfl⟩, by rw [dist_eq_norm]; linarith⟩
  apply ContinuousLinearMap.ext
  intro x
  apply congrFun (Continuous.ext_on hd S.continuous (L.mkContinuous C hL).continuous ?_) x
  intro y hy
  obtain ⟨n,v,rfl⟩ := Set.mem_iUnion.mp hy
  exact (hS.2 n v).trans (localEq n v).symm

end InvariantProjections
