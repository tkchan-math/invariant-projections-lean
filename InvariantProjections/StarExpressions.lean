import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Tactic
import Mathlib.Algebra.Star.Subalgebra

namespace InvariantProjections

/-- Expressions in one noncommuting variable and its adjoint. -/
inductive StarExpr
  | var
  | scalar (c : ℂ)
  | plus (p q : StarExpr)
  | times (p q : StarExpr)
  | adj (p : StarExpr)

namespace StarExpr
open Filter
variable {A : Type*} [CStarAlgebra A]

noncomputable def eval (x : A) : StarExpr → A
  | var => x
  | scalar c => algebraMap ℂ A c
  | plus p q => p.eval x + q.eval x
  | times p q => p.eval x * q.eval x
  | adj p => star (p.eval x)

/-- Every element of the algebraic star algebra of a generator has a finite expression. -/
theorem exists_eval {x b : A} (h : b ∈ StarAlgebra.adjoin ℂ ({x} : Set A)) :
    ∃ p : StarExpr, p.eval x = b := by
  induction h using StarAlgebra.adjoin_induction with
  | mem z hz => exact ⟨var, (Set.mem_singleton_iff.mp hz).symm⟩
  | algebraMap c => exact ⟨scalar c, rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨plus p q,rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨times p q,rfl⟩
  | star a _ ha =>
    obtain ⟨p,rfl⟩ := ha
    exact ⟨adj p,rfl⟩

theorem map_eval {B : Type*} [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B) (x : A) (p : StarExpr) :
    f (p.eval x) = p.eval (f x) := by
  induction p with
  | scalar c => exact f.commutes c
  | adj p ih => change f (star _) = star _; rw [map_star, ih]
  | _ => simp [eval, *]

/-- A uniform norm bound on the unit ball, valid in every ambient C*-algebra. -/
noncomputable def size : StarExpr → ℝ
  | var => 1
  | scalar c => ‖c‖
  | plus p q => p.size + q.size
  | times p q => p.size * q.size
  | adj p => p.size

theorem size_nonneg (p : StarExpr) : 0 ≤ p.size := by
  induction p <;> simp only [size] <;> positivity

theorem norm_eval_le {x : A} (hx : ‖x‖ ≤ 1) (p : StarExpr) : ‖p.eval x‖ ≤ p.size := by
  induction p with
  | var => exact hx
  | scalar c =>
    change ‖algebraMap ℂ A c‖ ≤ ‖c‖
    rcases subsingleton_or_nontrivial A with h | h
    · rw [Subsingleton.elim (algebraMap ℂ A c) 0, norm_zero]
      exact norm_nonneg _
    · exact (norm_algebraMap' A c).le
  | plus p q hp hq => exact (norm_add_le _ _).trans (add_le_add hp hq)
  | times p q hp hq =>
    exact (norm_mul_le _ _).trans (mul_le_mul hp hq (norm_nonneg _) p.size_nonneg)
  | adj p hp => simpa [size,eval] using hp

/-- A Lipschitz constant independent of the dimension and of the representation. -/
noncomputable def lip : StarExpr → ℝ
  | var => 1
  | scalar _ => 0
  | plus p q => p.lip + q.lip
  | times p q => p.lip * q.size + p.size * q.lip
  | adj p => p.lip

theorem lip_nonneg (p : StarExpr) : 0 ≤ p.lip := by
  induction p with
  | times p q hp hq => exact add_nonneg (mul_nonneg hp q.size_nonneg) (mul_nonneg p.size_nonneg hq)
  | plus p q hp hq => exact add_nonneg hp hq
  | _ => simp_all [lip]

theorem perturbation {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (p : StarExpr) :
    ‖p.eval x - p.eval y‖ ≤ p.lip * ‖x - y‖ := by
  induction p with
  | var => simp [eval, lip]
  | scalar c => simp [eval, lip]
  | adj p hp => simpa [eval, lip, ← star_sub] using hp
  | plus p q hp hq =>
    have he : (p.plus q).eval x - (p.plus q).eval y =
        (p.eval x - p.eval y) + (q.eval x - q.eval y) := by simp only [eval]; abel
    rw [he, lip, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hp hq)
  | times p q hp hq =>
    have he : (p.times q).eval x - (p.times q).eval y =
        (p.eval x - p.eval y) * q.eval x + p.eval y * (q.eval x - q.eval y) := by
      simp only [eval, sub_mul, mul_sub]; abel
    rw [he]
    calc
      _ ≤ ‖p.eval x - p.eval y‖ * ‖q.eval x‖ + ‖p.eval y‖ * ‖q.eval x - q.eval y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (p.lip * ‖x - y‖) * q.size + p.size * (q.lip * ‖x - y‖) := by
        apply add_le_add
        · exact mul_le_mul hp (norm_eval_le hx q) (norm_nonneg _) (mul_nonneg p.lip_nonneg (norm_nonneg _))
        · exact mul_le_mul (norm_eval_le hy p) hq (norm_nonneg _) p.size_nonneg
      _ = _ := by rw [lip]; ring

theorem eval_mem_elemental (x : A) (p : StarExpr) : p.eval x ∈ StarAlgebra.elemental ℂ x := by
  induction p with
  | var => exact StarAlgebra.elemental.self_mem ℂ x
  | scalar c => exact algebraMap_mem _ c
  | plus p q hp hq => exact add_mem hp hq
  | times p q hp hq => exact mul_mem hp hq
  | adj p hp => exact star_mem hp

/-- The generation argument applies a different expression at each stage.
Controlling its Lipschitz constant times the tail error allows the constants to grow. -/
theorem mem_elemental_of_stage_expressions {x b : A} {stage : ℕ → A} (p : ℕ → StarExpr)
    (hx : ‖x‖ ≤ 1) (hstage : ∀ n, ‖stage n‖ ≤ 1)
    (exact_at_stage : ∀ᶠ n in Filter.atTop, (p n).eval (stage n) = b)
    (small : Filter.Tendsto (fun n => (p n).lip * ‖x - stage n‖) Filter.atTop (nhds 0)) :
    b ∈ StarAlgebra.elemental ℂ x := by
  apply (StarAlgebra.elemental.isClosed ℂ x).mem_of_tendsto (b := atTop) (f := fun n => (p n).eval x) _
    (Filter.Eventually.of_forall fun n => eval_mem_elemental x (p n))
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) _ small
  filter_upwards [exact_at_stage] with n hn
  rw [dist_eq_norm, ← hn]
  exact perturbation hx (hstage n) (p n)

end StarExpr
end InvariantProjections
