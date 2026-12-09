import InvariantProjections.Bicommutant
import Minimal.Limit

namespace InvariantProjections
open IspMinimal ContinuousLinearMap Filter InnerProductSpace
open scoped InnerProductSpace Topology

noncomputable section
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace E] in
/-- An operator commuting with every rank-one operator acts by the same scalar
on each vector. The scalar is the matrix coefficient at a fixed unit vector. -/
theorem scalar_of_commutes_rankOne (T : E →L[ℂ] E) (e : E) (he : ‖e‖ = 1)
    (h : ∀ v : E, Commute T (rankOne ℂ v e)) :
    ∀ v, T v = ⟪e,T e⟫_ℂ • v := by
  intro v
  have hv := congrArg (fun A : E →L[ℂ] E => A e) (h v).eq
  change T (⟪e,e⟫_ℂ • v) = ⟪e,T e⟫_ℂ • v at hv
  simpa [inner_self_eq_norm_sq_to_K,he] using hv

/-- Compression of any operator in the commutant of a full matrix action
to an embedded copy of the defining module is a scalar. -/
theorem compression_scalar (π : (E →L[ℂ] E) →⋆ₐ[ℂ] (H →L[ℂ] H))
    (J : E →ₗᵢ[ℂ] H) (action : ∀ (A : E →L[ℂ] E) v, π A (J v) = J (A v))
    (T : H →L[ℂ] H) (comm : ∀ A, Commute T (π A)) (e : E) (he : ‖e‖ = 1) :
    ∀ v, adj J (T (J v)) = ⟪J e,T (J e)⟫_ℂ • v := by
  let C := adj J ∘L T ∘L J.toContinuousLinearMap
  have hleft (A : E →L[ℂ] E) (u : H) : adj J (π A u) = A (adj J u) := by
    apply ext_inner_left ℂ
    intro v
    calc
      ⟪v, adj J (π A u)⟫_ℂ = ⟪J v,π A u⟫_ℂ := inner_adj J _ _
      _ = ⟪star (π A) (J v),u⟫_ℂ := (adjoint_inner_left (π A) u (J v)).symm
      _ = ⟪J ((star A) v),u⟫_ℂ := by rw [← map_star,action]
      _ = ⟪(star A) v,adj J u⟫_ℂ := (inner_adj J _ _).symm
      _ = ⟪v,A (adj J u)⟫_ℂ := adjoint_inner_left A _ _
  have hC (A : E →L[ℂ] E) : Commute C A := by
    apply ContinuousLinearMap.ext
    intro v
    change adj J (T (J (A v))) = A (adj J (T (J v)))
    rw [← action,← hleft]
    exact congrArg (adj J) (congrArg (fun b : H →L[ℂ] H => b (J v)) (comm A).eq)
  intro v
  calc
    _ = ⟪e,C e⟫_ℂ • v := scalar_of_commutes_rankOne C e he (fun w => hC _) v
    _ = _ := congrArg (fun c : ℂ => c • v) (inner_adj J _ _)

/-- A matrix chain acting on its pure Hilbert-space limit has scalar commutant.
The embedded unit vectors all represent the same reference vector. -/
theorem scalar_of_local_actions {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, CompleteSpace (K n)]
    (V : ∀ n, K n →ₗᵢ[ℂ] K (n+1)) (J : ∀ n, K n →ₗᵢ[ℂ] H) (hJ : IsEmbed V J)
    (π : ∀ n, (K n →L[ℂ] K n) →⋆ₐ[ℂ] (H →L[ℂ] H))
    (action : ∀ n (A : K n →L[ℂ] K n) v, π n A (J n v) = J n (A v))
    (e : ∀ n, K n) (hn : ∀ n, ‖e n‖ = 1) (he : ∀ n, J n (e n) = J 0 (e 0))
    (T : H →L[ℂ] H) (comm : ∀ n A, Commute T (π n A)) :
    ∃ c : ℂ, T = c • (1 : H →L[ℂ] H) := by
  let c := ⟪J 0 (e 0),T (J 0 (e 0))⟫_ℂ
  refine ⟨c,?_⟩
  have hproj (x : H) : Tendsto (fun n => proj (J n) x) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N,hN⟩ := hJ.dense x (δ/2) (half_pos hδ)
    refine ⟨N,fun n hn' => ?_⟩
    obtain ⟨v,hv⟩ := hN n hn'
    rw [dist_comm, dist_eq_norm]
    exact ((norm_sub_proj_le (J n) x v).trans hv).trans_lt (half_lt_self hδ)
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have h (n : ℕ) : ⟪proj (J n) y,T (proj (J n) x)⟫_ℂ = ⟪proj (J n) y,c • proj (J n) x⟫_ℂ := by
    let u := adj (J n) x
    let v := adj (J n) y
    have hc := compression_scalar (π n) (J n) (action n) T (comm n) (e n) (hn n) u
    rw [he n] at hc
    change ⟪J n v,T (J n u)⟫_ℂ = ⟪J n v,c • J n u⟫_ℂ
    calc
      _ = ⟪v,adj (J n) (T (J n u))⟫_ℂ := (inner_adj (J n) _ _).symm
      _ = ⟪v,c • u⟫_ℂ := congrArg (fun w => ⟪v,w⟫_ℂ) hc
      _ = ⟪J n v,J n (c • u)⟫_ℂ := ((J n).inner_map_map _ _).symm
      _ = _ := by rw [map_smul]
  have h1 := (hproj y).inner (𝕜 := ℂ) ((T.continuous.tendsto x).comp (hproj x))
  have h2 := (hproj y).inner (𝕜 := ℂ) ((hproj x).const_smul c)
  exact tendsto_nhds_unique_of_eventuallyEq h1 h2 (Eventually.of_forall h)

/-- If the commutant of the represented local matrices consists of scalars,
their bicommutant contains every bounded operator on the pure limit. -/
theorem bicommutant_contains_all_of_scalar_commutant (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (h : ∀ T : H →L[ℂ] H, (∀ A ∈ S, Commute A T) → ∃ c : ℂ, T = c • 1)
    (b : H →L[ℂ] H) : b ∈ bicommutant S := by
  rw [← SetLike.mem_coe, coe_bicommutant]
  intro T hT
  obtain ⟨c,rfl⟩ := h T hT
  rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]

/-- A choice of unit vector at the first site determines a compatible
reference vector at every finite level of a pure matrix tower. -/
theorem exists_reference_vectors {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] (V : ∀ n, K n →ₗᵢ[ℂ] K (n+1))
    (J : ∀ n, K n →ₗᵢ[ℂ] H) (hJ : IsEmbed V J) (e0 : K 0) (h0 : ‖e0‖ = 1) :
    ∃ e : ∀ n, K n, (∀ n, ‖e n‖ = 1) ∧ ∀ n, J n (e n) = J 0 (e 0) := by
  let e := Nat.rec (motive := K) e0 (fun n v => V n v)
  refine ⟨e,?_,?_⟩
  · intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact ((V n).norm_map _).trans ih
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (hJ.comp n _).trans ih

end
end InvariantProjections
