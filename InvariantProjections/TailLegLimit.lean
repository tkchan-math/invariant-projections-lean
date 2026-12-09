import InvariantProjections.LocalLegs
import InvariantProjections.TailMatrixAction

namespace InvariantProjections.Tolerance
open IspMinimal TailBasis Filter
open scoped Classical InnerProductSpace BoundedContinuousFunction

noncomputable section
variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

private theorem prefix_eq_eventually_iff {A : ℕ → Type} (x y : ∀ i, A i) :
    ∀ᶠ n in atTop, ((fun i : Fin n => x i.val) = (fun i : Fin n => y i.val) ↔ x = y) := by
  by_cases e : x = y
  · subst y
    simp
  · have h : ∃ i, x i ≠ y i := Function.ne_iff.mp e
    obtain ⟨i,hi⟩ := h
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    exact ⟨fun q => (hi (congrFun q ⟨i,by omega⟩)).elim,fun q => (e q).elim⟩

/-- On any signed fiber the bounded-prefix auxiliary matrix units eventually
have exactly the matrix coefficients of identity on the binary coordinates
times the rank-one operator between the prescribed complementary words. -/
theorem exists_auxiliary_limit_coefficients (s : ℕ → Bool) :
    ∃ u : HilbertBasis (Word (B.reference s)) ℂ H,
      ∀ (a b : Word (fun i => (B.site i).j)) (x y : Word (B.reference s)),
        ∀ᶠ n in atTop,
          ⟪u x,sectionHom hJ n (B.auxUnit n (restrict _ n a) (restrict _ n b)) s (u y)⟫_ℂ =
            if (fun i => (x.val i).1) = (fun i => (y.val i).1) ∧
                (fun i => (x.val i).2) = a.val ∧ (fun i => (y.val i).2) = b.val
            then 1 else 0 := by
  obtain ⟨u,_,hu⟩ := exists_tail_matrix_coordinates hJ s
  refine ⟨u,fun a b x y => ?_⟩
  obtain ⟨m,hm⟩ := x.property
  obtain ⟨k,hk⟩ := y.property
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop k,
    prefix_eq_eventually_iff (fun i => (x.val i).1) (fun i => (y.val i).1),
    prefix_eq_eventually_iff (fun i => (x.val i).2) a.val,
    prefix_eq_eventually_iff (fun i => (y.val i).2) b.val] with n hx hy e₁ e₂ e₃
  have tail : ∀ i ≥ n, x.val i = y.val i := fun i hi =>
    (hm i (hx.trans hi)).trans (hk i (hy.trans hi)).symm
  rw [hu,ite_eq_left tail,B.auxUnit_coefficient]
  exact if_congr (and_congr e₁ (and_congr e₂ e₃)) rfl rfl

end
end InvariantProjections.Tolerance
