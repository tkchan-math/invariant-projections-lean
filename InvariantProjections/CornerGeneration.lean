import InvariantProjections.VectorTraceExtension

namespace InvariantProjections
open ContinuousLinearMap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two bounded maps between the Hilbert spaces preserve strong approximation
when applied on either side. This allows the compressed algebra to act on
the range of the projection with its own identity. -/
theorem sandwich_bicommutant_mem {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : StarSubalgebra ℂ (H →L[ℂ] H)) (N : VonNeumannAlgebra K)
    (P : H →L[ℂ] K) (V : K →L[ℂ] H) (local_mem : ∀ A ∈ S, P.comp (A.comp V) ∈ N)
    {T : H →L[ℂ] H} (hT : T ∈ bicommutant S) : P.comp (T.comp V) ∈ N := by
  rw [← SetLike.mem_coe, ← N.centralizer_centralizer]
  intro C hC
  apply ContinuousLinearMap.ext
  intro x
  symm
  change P (T (V (C x))) = C (P (T (V x)))
  let E : Set (H × H) := {z | P z.1 = C (P z.2)}
  have closed : IsClosed E := isClosed_eq (P.continuous.comp continuous_fst)
    (C.continuous.comp (P.continuous.comp continuous_snd))
  apply closure_minimal (t := E) _ closed (pair_mem_orbit_closure S hT (V (C x)) (V x))
  rintro _ ⟨A,rfl⟩
  exact congrArg (fun op : K →L[ℂ] K => op x) (hC _ (local_mem A A.property))

/-- If a von Neumann algebra contains every compression of a star algebra,
it contains the compressions of its entire bicommutant. The compressing
operator need not belong to the approximating algebra. -/
theorem compressed_bicommutant_mem (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (N : VonNeumannAlgebra H) (Q : H →L[ℂ] H)
    (local_mem : ∀ A ∈ S, Q * A * Q ∈ N) {T : H →L[ℂ] H} (hT : T ∈ bicommutant S) :
    Q * T * Q ∈ N :=
  sandwich_bicommutant_mem S N Q Q local_mem hT

/-- The reference vector separates its corner when it is cyclic for the
ambient algebra and satisfies the compressed trace identity. -/
theorem corner_separating_of_compressed_trace (M : VonNeumannAlgebra H) (Ω : H)
    (Q : H →L[ℂ] H) (cyclic : DenseRange fun A : M => (A : H →L[ℂ] H) Ω)
    (trace : ∀ A ∈ M, ∀ D ∈ M, ⟪Ω,A (Q (D Ω))⟫_ℂ = ⟪Ω,D (Q (A Ω))⟫_ℂ)
    {X : H →L[ℂ] H} (hX : X ∈ M) (right : X * Q = X) (zero : X Ω = 0) : X = 0 := by
  let D := star X * X
  have hD := M.mul_mem (M.star_mem' hX) hX
  have dQ : D * Q = D := by
    change (star X * X) * Q = _
    rw [mul_assoc,right]
  have dΩ : D Ω = 0 := by change star X (X Ω) = 0; rw [zero,map_zero]
  have vanish (A : M) : X ((A : H →L[ℂ] H) Ω) = 0 := by
    let a := (A : H →L[ℂ] H)
    have h := trace (star a * D) (M.mul_mem (M.star_mem' A.property) hD) a A.property
    change ⟪Ω,(star a * (D * Q)) (a Ω)⟫_ℂ = ⟪Ω,a (Q (star a (D Ω)))⟫_ℂ at h
    rw [dQ,dΩ,map_zero,map_zero,map_zero,inner_zero_right] at h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change ⟪Ω,a.adjoint (X.adjoint (X (a Ω)))⟫_ℂ = 0 at h
    simpa only [adjoint_inner_right] using h
  exact ContinuousLinearMap.ext fun x => cyclic.induction_on
    (p := fun z => X z = 0) x (isClosed_eq X.continuous continuous_const) vanish

end InvariantProjections
