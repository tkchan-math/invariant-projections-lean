import InvariantProjections.SignedFactorSite

namespace InvariantProjections
open IspMinimal
open scoped InnerProductSpace

noncomputable section
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

/-- A scalar site vector tensored with a vector at the preceding stage. -/
def slotVector (u : Pw d ℂ) (v : K) : Pw d K := WithLp.toLp 2 (fun i => u i • v)

theorem slotVector_inner (u t : Pw d ℂ) (v w : K) :
    ⟪slotVector u v,slotVector t w⟫_ℂ = ⟪u,t⟫_ℂ * ⟪v,w⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪u i • v,t i • w⟫_ℂ = ⟪u i,t i⟫_ℂ * _
  rw [inner_smul_left,inner_smul_right,RCLike.inner_apply']
  ring

theorem slotVector_lift (A : K →L[ℂ] K) (u : Pw d ℂ) (v : K) :
    lift d A (slotVector u v) = slotVector u (A v) := by
  apply PiLp.ext
  intro i
  exact A.map_smul (u i) v

theorem slotVector_signed (hd : 1 ≤ d) (s : Bool) (v : K) :
    slotVector (signedEmbed hd s (1 : ℂ)) v = signedEmbed hd s v := by
  apply PiLp.ext
  intro i
  change ((if s = true ∧ i = Fin.last d then -1 else 1 : ℂ →L[ℂ] ℂ)
    (Vmap d ℂ 1 i)) • v =
    (if s = true ∧ i = Fin.last d then -1 else 1 : K →L[ℂ] K) (Vmap d K v i)
  by_cases h₀ : i = 0 <;> by_cases h₁ : i = Fin.last d <;> cases s <;>
    simp_all [Vmap_apply,sing_apply]

variable [FiniteDimensional ℂ K] {I L : Type} [Fintype I] [Fintype L]

/-- The full product basis, with every matrix index retained. -/
theorem exists_slot_basis (u : OrthonormalBasis I ℂ (Pw d ℂ)) (b : OrthonormalBasis L ℂ K) :
    ∃ c : OrthonormalBasis (I × L) ℂ (Pw d K),
      ∀ i j, c (i,j) = slotVector (u i) (b j) := by
  classical
  let v (a : I × L) := slotVector (u a.1) (b a.2)
  have orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro a e
    change ⟪slotVector (u a.1) (b a.2),slotVector (u e.1) (b e.2)⟫_ℂ = _
    rw [slotVector_inner,orthonormal_iff_ite.mp u.orthonormal,orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : a.1 = e.1 <;> by_cases k : a.2 = e.2 <;> simp_all [Prod.ext_iff]
  have card : Module.finrank ℂ (Pw d K) = Fintype.card (I × L) := by
    rw [finrank_Pw,Fintype.card_prod,← Module.finrank_eq_card_basis b.toBasis,
      ← Module.finrank_eq_card_basis u.toBasis,finrank_Pw,Module.finrank_self,one_mul,mul_comm]
  let S : Set (I × L) := Set.univ
  have orth' : Orthonormal ℂ (S.domRestrict v) := orth.comp _ Subtype.val_injective
  obtain ⟨c,hc⟩ := orth'.exists_orthonormalBasis_extension_of_card_eq card
  exact ⟨c,fun i j => hc (i,j) (Set.mem_univ _)⟩

end
end InvariantProjections
