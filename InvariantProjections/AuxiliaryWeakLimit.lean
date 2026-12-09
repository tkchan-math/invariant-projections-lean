import InvariantProjections.AuxiliaryFiberAction
import InvariantProjections.WeakBasisLimit

namespace InvariantProjections.Tolerance
open IspMinimal TailBasis MeasuredBasis Filter
open scoped InnerProductSpace Topology BoundedContinuousFunction Classical
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- The complementary matrix units are weak operator limits of the specified
finite matrices on every signed fiber. Their coordinates act identically on
the binary word and replace just the complementary word. -/
theorem exists_auxiliary_fiber_weak_limit (s : ℕ → Bool) :
    let K := Word (fun i => (B.site i).j)
    let I := Word s × K
    ∃ v : HilbertBasis I ℂ H, ∀ a b : K,
      let T := v.repr.symm.conjStarAlgEquiv (auxiliaryMatrixUnit (I := Word s) a b)
      ∀ x y : H, Tendsto (fun n => ⟪y,sectionHom hJ n
        (B.auxUnit n (restrict _ n a) (restrict _ n b)) s x⟫_ℂ) atTop (𝓝 ⟪y,T x⟫_ℂ) := by
  intro K I
  obtain ⟨v,hv⟩ := exists_auxiliary_fiber_action hJ s
  refine ⟨v,fun a b => ?_⟩
  intro T
  obtain ⟨hbound,hcoeff⟩ := hv a b
  apply weak_limit_of_basis v hbound
  intro i k
  have eq : ⟪v i,T (v k)⟫_ℂ =
      ⟪v.repr (v i),auxiliaryMatrixUnit a b (v.repr (v k))⟫_ℂ := by
    rw [← v.repr.inner_map_map]
    change ⟪v.repr (v i),v.repr (v.repr.symm (auxiliaryMatrixUnit a b (v.repr (v k))))⟫_ℂ = _
    rw [v.repr.apply_symm_apply]
  rw [eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [hcoeff i k] with n hn
  exact hn.symm

end
end InvariantProjections.Tolerance
