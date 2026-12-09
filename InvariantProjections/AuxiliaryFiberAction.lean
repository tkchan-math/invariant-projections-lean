import InvariantProjections.TailLegLimit
import InvariantProjections.AuxiliaryMatrixUnits
import InvariantProjections.FiniteTensorModel

namespace InvariantProjections.Tolerance
open IspMinimal TailBasis Filter MeasuredBasis
open scoped InnerProductSpace BoundedContinuousFunction Classical

noncomputable section
variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- On each signed fiber the complementary prefix matrices are uniformly
bounded. In binary and complementary word coordinates their matrix entries
stabilize to those of the actual complementary matrix unit. -/
theorem exists_auxiliary_fiber_action (s : ℕ → Bool) :
    let K := Word (fun i => (B.site i).j)
    let I := Word s × K
    ∃ v : HilbertBasis I ℂ H, ∀ a b : K,
      (∀ n, ‖sectionHom hJ n (B.auxUnit n (restrict _ n a) (restrict _ n b)) s‖ ≤ 1) ∧
      ∀ x y : I, ∀ᶠ n in atTop,
        ⟪v x,sectionHom hJ n (B.auxUnit n (restrict _ n a) (restrict _ n b)) s (v y)⟫_ℂ =
          ⟪v.repr (v x),auxiliaryMatrixUnit a b (v.repr (v y))⟫_ℂ := by
  intro K I
  obtain ⟨u,hu⟩ := exists_auxiliary_limit_coefficients hJ s
  let e : Word (B.reference s) ≃ I := split s (fun i => (B.site i).j)
  let g : I → H := (u : Word (B.reference s) → H) ∘ e.symm
  have orth : Orthonormal ℂ g := u.orthonormal.comp e.symm e.symm.injective
  have total : ⊤ ≤ (Submodule.span ℂ (Set.range g)).topologicalClosure := by
    simp [g,Set.range_comp,e.symm.surjective.range_eq,u.dense_span]
  let v := HilbertBasis.mk orth total
  have hv (x : I) : v x = u (e.symm x) := by
    change (HilbertBasis.mk orth total) x = g x
    rw [HilbertBasis.coe_mk]
  refine ⟨v,fun a b => ⟨fun n => ?_,fun x y => ?_⟩⟩
  · exact ((sectionHom hJ n _).norm_coe_le_norm s).trans
      ((sectionHom_isometric hJ n _).le.trans (B.auxUnit_norm_le_one n _ _))
  · rw [v.repr_self,v.repr_self,auxiliaryMatrixUnit_coefficient]
    filter_upwards [hu a b (e.symm x) (e.symm y)] with n hn
    rw [hv,hv,hn]
    have he {D : ℕ → Type} {r : ∀ i, D i} (p q : Word r) : p.val = q.val ↔ p = q := Subtype.ext_iff.symm
    exact if_congr (and_congr (he x.1 y.1) (and_congr (he x.2 a) (he y.2 b))) rfl rfl

end
end InvariantProjections.Tolerance
