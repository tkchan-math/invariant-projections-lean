import InvariantProjections.CompatibleOperators
import InvariantProjections.MatrixRepresentation
import InvariantProjections.Amplification

namespace InvariantProjections
open IspMinimal ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section
namespace Tolerance
variable (B : Tolerance)

abbrev Mat (n : ℕ) := (B.level n).K →L[ℂ] (B.level n).K

def inclusion (m : ℕ) : B.Mat m →⋆ₐ[ℂ] B.Mat (m + 1) :=
  amplify (B.step m (B.level m)).d

/-- The exact matrix inclusions, composed along a finite interval. -/
def inclusionTo {n m : ℕ} (h : n ≤ m) : B.Mat n →⋆ₐ[ℂ] B.Mat m :=
  Nat.leRecOn (C := fun j => B.Mat n →⋆ₐ[ℂ] B.Mat j) h
    (@fun j f => (B.inclusion j).comp f) (StarAlgHom.id ℂ _)

theorem inclusionTo_self (n : ℕ) : B.inclusionTo (n.le_refl) = StarAlgHom.id ℂ _ :=
  Nat.leRecOn_self _

theorem inclusionTo_succ {n m : ℕ} (hm : n ≤ m) :
    B.inclusionTo (Nat.le_succ_of_le hm) = (B.inclusion m).comp (B.inclusionTo hm) :=
  Nat.leRecOn_succ hm _

theorem inclusionTo_comp {n m : ℕ} (h : n + 1 ≤ m) :
    (B.inclusionTo h).comp (B.inclusion n) = B.inclusionTo ((Nat.le_succ n).trans h) := by
  induction m, h using Nat.le_induction with
  | base => rw [B.inclusionTo_self, B.inclusionTo_succ (n.le_refl), B.inclusionTo_self]; rfl
  | succ m h ih =>
    rw [B.inclusionTo_succ h, B.inclusionTo_succ ((Nat.le_succ n).trans h), StarAlgHom.comp_assoc, ih]

variable {B} {s : ℕ → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower s).V J)

include hJ

omit [CompleteSpace H] in
private theorem tailEmbed (n : ℕ) : IsEmbed (fun j => (B.signedTower s).V (n+j)) (fun j => J (n+j)) where
  comp j := hJ.comp (n+j)
  dense x δ hδ := by
    obtain ⟨N,hN⟩ := hJ.dense x δ hδ
    exact ⟨N,fun j hj => hN (n+j) (by omega)⟩

/-- At every later signed level the same matrix acts by its exact amplification. -/
private theorem exists_localOp (n : ℕ) (A : B.Mat n) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ ‖A‖ ∧ ∀ m (hm : n ≤ m) (v : (B.level m).K),
      T (J m v) = J m (B.inclusionTo hm A v) := by
  let liftA (j : ℕ) := B.inclusionTo (Nat.le_add_right n j) A
  obtain ⟨T,hT,_⟩ := existsUnique_extension (tailEmbed hJ n) liftA ‖A‖ (norm_nonneg _)
    (fun j => NonUnitalStarAlgHom.norm_apply_le _ _) (by
      intro j v
      change B.inclusionTo (Nat.le_add_right n (j+1)) A ((B.signedTower s).V (n+j) v) = _
      rw [B.inclusionTo_succ (Nat.le_add_right n j), StarAlgHom.comp_apply]
      exact lift_signedEmbed (by have := (B.step (n+j) (B.level (n+j))).hd; omega) (s (n+j)) (liftA j) v)
  refine ⟨T,hT.1,fun m hm => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact hT.2 j

def localOp (n : ℕ) (A : B.Mat n) : H →L[ℂ] H := (exists_localOp hJ n A).choose

theorem localOp_apply {n m : ℕ} (hm : n ≤ m) (A : B.Mat n) (v : (B.level m).K) :
    localOp hJ n A (J m v) = J m (B.inclusionTo hm A v) :=
  (exists_localOp hJ n A).choose_spec.2 m hm v

omit [CompleteSpace H] in
theorem ext_later (n : ℕ) {F G : H →L[ℂ] H}
    (h : ∀ m, n ≤ m → ∀ v : (B.level m).K, F (J m v) = G (J m v)) : F = G := by
  have hd : Dense (⋃ (m : ℕ) (_ : n ≤ m), Set.range (J m)) := by
    intro x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hJ.dense x (ε/2) (by linarith)
    obtain ⟨v,hv⟩ := hN (max n N) (le_max_right _ _)
    exact ⟨_,Set.mem_iUnion₂.mpr ⟨max n N,le_max_left _ _,v,rfl⟩,by rw [dist_eq_norm]; exact lt_of_le_of_lt hv (half_lt_self hε)⟩
  ext x
  apply congrFun (Continuous.ext_on hd F.continuous G.continuous ?_) x
  rintro _ hy
  obtain ⟨m,hm,v,rfl⟩ := Set.mem_iUnion₂.mp hy
  exact h m hm v

private theorem localOp_star (n : ℕ) (A : B.Mat n) :
    localOp hJ n (star A) = star (localOp hJ n A) := by
  change localOp hJ n (star A) = adjoint (localOp hJ n A)
  rw [eq_adjoint_iff]
  have hd : Dense (⋃ (m : ℕ) (_ : n ≤ m), Set.range (fun p : (B.level m).K × (B.level m).K =>
      (J m p.1, J m p.2))) := by
    intro p
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hJ.dense p.1 (ε/2) (by linarith)
    obtain ⟨M,hM⟩ := hJ.dense p.2 (ε/2) (by linarith)
    let m := max n (max N M)
    obtain ⟨v,hv⟩ := hN m ((le_max_left N M).trans (le_max_right n _))
    obtain ⟨w,hw⟩ := hM m ((le_max_right N M).trans (le_max_right n _))
    refine ⟨(J m v, J m w),Set.mem_iUnion₂.mpr ⟨m,le_max_left _ _,(v,w),rfl⟩,?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨lt_of_le_of_lt hv (half_lt_self hε), lt_of_le_of_lt hw (half_lt_self hε)⟩
  intro v w
  apply hd.induction (P := fun p : H × H =>
    ⟪localOp hJ n (star A) p.1, p.2⟫_ℂ = ⟪p.1, localOp hJ n A p.2⟫_ℂ) _ _ (v,w)
  · rintro _ hy
    obtain ⟨m,hm,⟨v,w⟩,rfl⟩ := Set.mem_iUnion₂.mp hy
    dsimp only
    rw [localOp_apply hJ hm, localOp_apply hJ hm, LinearIsometry.inner_map_map,
      LinearIsometry.inner_map_map, map_star, star_eq_adjoint, adjoint_inner_left]
  · exact isClosed_eq (((localOp hJ n (star A)).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((localOp hJ n A).continuous.comp continuous_snd))

def localHom (n : ℕ) : B.Mat n →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := localOp hJ n
  map_one' := by
    apply ext_later hJ n
    intro m hm v
    rw [localOp_apply hJ hm, map_one]; rfl
  map_zero' := by
    apply ext_later hJ n
    intro m hm v
    rw [localOp_apply hJ hm, map_zero, zero_apply, map_zero, zero_apply]
  map_mul' x y := by
    apply ext_later hJ n
    intro m hm v
    simp only [mul_apply_eq_comp, localOp_apply hJ hm, map_mul]
  map_add' x y := by
    apply ext_later hJ n
    intro m hm v
    simp only [add_apply, localOp_apply hJ hm, map_add]
  commutes' c := by
    apply ext_later hJ n
    intro m hm v
    rw [localOp_apply hJ hm, show B.inclusionTo hm (algebraMap ℂ (B.Mat n) c) = algebraMap ℂ (B.Mat m) c from (B.inclusionTo hm).commutes c]
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' := localOp_star hJ n

/-- The genuine unital star representation furnished by any signed completion. -/
def matrixRepresentation : MatrixRepresentation B (H →L[ℂ] H) where
  map := localHom hJ
  compatible n A := by
    apply ext_later hJ (n+1)
    intro m hm v
    let h := (Nat.le_succ n).trans hm
    change localOp hJ (n+1) (B.inclusion n A) (J m v) = localOp hJ n A (J m v)
    rw [localOp_apply hJ hm, localOp_apply hJ h]
    exact congrArg (fun f : B.Mat n →⋆ₐ[ℂ] B.Mat m => J m (f A v)) (B.inclusionTo_comp hm)

theorem matrixRepresentation_apply (n : ℕ) (A : B.Mat n) (v : (B.level n).K) :
    (matrixRepresentation hJ).map n A (J n v) = J n (A v) := by
  change localOp hJ n A (J n v) = _
  rw [localOp_apply hJ n.le_refl, B.inclusionTo_self]; rfl

end Tolerance
end
end InvariantProjections
