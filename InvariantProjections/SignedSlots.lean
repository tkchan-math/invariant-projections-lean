import Minimal.Slots

namespace InvariantProjections
open IspMinimal
open scoped InnerProductSpace

noncomputable section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

/-- Negate the last slot when the sign is negative. -/
def signLast (negative : Bool) : Pw d K →L[ℂ] Pw d K :=
  coord fun i => if negative = true ∧ i = Fin.last d then -1 else 1

private theorem signLast_apply (s : Bool) (v : Pw d K) (i : Fin (d + 1)) :
    signLast s v i = if s = true ∧ i = Fin.last d then -(v i) else v i := by
  simp only [signLast, coord_apply]
  split <;> simp

theorem norm_signLast (s : Bool) (v : Pw d K) : ‖signLast s v‖ = ‖v‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [norm_sq_Pw, norm_sq_Pw]
  apply Finset.sum_congr rfl
  intro i _
  rw [signLast_apply]
  split <;> simp

private theorem signLast_lift (s : Bool) (A : K →L[ℂ] K) (v : Pw d K) :
    lift d A (signLast s v) = signLast s (lift d A v) := by
  apply PiLp.ext
  intro i
  simp only [lift_apply, signLast_apply]
  split <;> simp

/-- The same stage operators are used for every choice of endpoint sign. -/
def signedEmbed (hd : 1 ≤ d) (s : Bool) : K →ₗᵢ[ℂ] Pw d K :=
  ⟨((signLast s) ∘L (Vmap d K)).toLinearMap, fun v => (norm_signLast s _).trans (norm_Vmap hd v)⟩

private theorem signedEmbed_apply (hd : 1 ≤ d) (s : Bool) (v : K) :
    signedEmbed hd s v = signLast s (Vmap d K v) := rfl

/-- Opposite reference signs give orthogonal ranges at a single matrix site.
The first and last coordinates contribute opposite inner products. -/
theorem signedEmbed_orthogonal (hd : 1 ≤ d) (v w : K) :
    ⟪signedEmbed hd false v,signedEmbed hd true w⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_add_of_mem (Fin.last d) 0 (Finset.mem_univ _)
    (Finset.mem_univ _) (zero_ne_last hd).symm]
  · simp [signedEmbed_apply,signLast_apply,Vmap_apply_last hd,Vmap_apply_zero hd,zero_ne_last hd]
  · intro i _ hi
    simp [signedEmbed_apply,signLast_apply,Vmap_apply_ne hi.2 hi.1,hi.1]

theorem signedEmbed_pair_orthonormal (hd : 1 ≤ d) (v : K) (hv : ‖v‖ = 1) :
    Orthonormal ℂ (fun s : Bool => signedEmbed hd s v) := by
  rw [orthonormal_iff_ite]
  intro s t
  cases s <;> cases t
  · simp [inner_self_eq_norm_sq_to_K,hv]
  · simpa using signedEmbed_orthogonal hd v v
  · simpa using (inner_eq_zero_symm.mp (signedEmbed_orthogonal hd v v))
  · simp [inner_self_eq_norm_sq_to_K,hv]

/-- The endpoint sign change is its own inverse. -/
theorem signLast_involutive (s : Bool) (v : Pw d K) : signLast s (signLast s v) = v := by
  apply PiLp.ext
  intro i
  simp only [signLast_apply]
  split <;> simp

def signEquiv (s : Bool) : Pw d K ≃ₗᵢ[ℂ] Pw d K :=
  LinearIsometryEquiv.ofLinearIsometry
    ⟨(signLast s).toLinearMap, norm_signLast s⟩ (signLast s).toLinearMap
    (LinearMap.ext fun v => signLast_involutive s v) (LinearMap.ext fun v => signLast_involutive s v)

theorem signEquiv_apply (s : Bool) (v : Pw d K) : signEquiv s v = signLast s v := rfl

/-- At one site the coordinate change moves the signed reference vector to the
positive one and applies the preceding coordinate change on every slot. -/
def nextCoordinates (s : Bool) (U : K ≃ₗᵢ[ℂ] K) : Pw d K ≃ₗᵢ[ℂ] Pw d K :=
  (signEquiv s).trans (LinearIsometryEquiv.piLpCongrRight 2 fun _ => U)

theorem nextCoordinates_embed (hd : 1 ≤ d) (s : Bool) (U : K ≃ₗᵢ[ℂ] K) (v : K) :
    nextCoordinates s U (signedEmbed hd s v) = signedEmbed hd false (U v) := by
  change lift d U.toContinuousLinearEquiv.toContinuousLinearMap (signLast s (signLast s (Vmap d K v))) =
    signLast false (Vmap d K (U v))
  rw [signLast_involutive, lift_Vmap]
  apply PiLp.ext
  intro i
  simp [signLast_apply]

theorem nextCoordinates_lift [CompleteSpace K] (s : Bool) (U : K ≃ₗᵢ[ℂ] K) (A : K →L[ℂ] K) (v : Pw d K) :
    nextCoordinates s U (lift d A v) = lift d (U.conjStarAlgEquiv A) (nextCoordinates s U v) := by
  change lift d U.toContinuousLinearEquiv.toContinuousLinearMap (signLast s (lift d A v)) = _
  rw [← signLast_lift]
  apply PiLp.ext
  intro i
  change U (A (signLast s v i)) = U (A (U.symm (U (signLast s v i))))
  rw [U.symm_apply_apply]

/-- Change the last endpoint extraction by the same sign as the embedding. -/
def signedPlus (d : ℕ) (s : Bool) : Pw d K →L[ℂ] K :=
  if s = true then -(Vplus d K) else Vplus d K

@[simp] theorem signedPlus_norm (s : Bool) (v : Pw d K) :
    ‖signedPlus d s v‖ = ‖Vplus d K v‖ := by
  cases s <;> simp [signedPlus]

@[simp] theorem minus_signedEmbed (hd : 1 ≤ d) (s : Bool) (v : K) :
    Vminus d K (signedEmbed hd s v) = v := by
  simp [signedEmbed_apply, Vminus_apply, signLast_apply, zero_ne_last hd,
    Vmap_apply_zero hd, smul_smul, sq2_mul_isq2]

@[simp] theorem plus_signedEmbed (hd : 1 ≤ d) (s : Bool) (v : K) :
    signedPlus d s (signedEmbed hd s v) = v := by
  cases s <;> simp [signedPlus, signedEmbed_apply, Vplus_apply, signLast_apply,
    Vmap_apply_last hd, smul_smul, sq2_mul_isq2]

theorem lift_signedEmbed (hd : 1 ≤ d) (s : Bool) (T : K →L[ℂ] K) (v : K) :
    lift d T (signedEmbed hd s v) = signedEmbed hd s (T v) := by
  simp only [signedEmbed_apply, signLast_lift, lift_Vmap]

theorem signedPlus_pair (s : Bool) (A : K →L[ℂ] K) (v w : Pw d K) :
    ⟪signedPlus d s w, A (signedPlus d s v)⟫_ℂ = ⟪Vplus d K w, A (Vplus d K v)⟫_ℂ := by
  cases s with
  | false => rfl
  | true =>
    change ⟪-(Vplus d K w), A (-(Vplus d K v))⟫_ℂ = _
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]

end
end InvariantProjections
