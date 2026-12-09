import InvariantProjections.SignedRepresentation
import InvariantProjections.GenerationBudget
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

namespace InvariantProjections
open IspMinimal Filter
open scoped Topology

open scoped BoundedContinuousFunction

noncomputable section
namespace Tolerance

variable (B : Tolerance)

/-- Unit vectors of opposite endpoint sign are brought into the same reference
coordinates site by site. Each change depends only on the finite prefix. -/
def coordinates (s : ℕ → Bool) (n : ℕ) : (B.level n).K ≃ₗᵢ[ℂ] (B.level n).K :=
  Nat.rec (motive := fun j => (B.level j).K ≃ₗᵢ[ℂ] (B.level j).K)
    (.refl ℂ _) (fun j U => nextCoordinates (s j) U) n

theorem coordinates_prefix {s t : ℕ → Bool} (n : ℕ) (h : ∀ j < n, s j = t j) :
    B.coordinates s n = B.coordinates t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nextCoordinates (s n) (B.coordinates s n) = nextCoordinates (t n) (B.coordinates t n)
    rw [h n (by omega), ih (fun j hj => h j (by omega))]

variable {B} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

def signedJ (s : ℕ → Bool) (n : ℕ) : (B.level n).K →ₗᵢ[ℂ] H :=
  (J n).comp (B.coordinates s n).toLinearIsometry

include hJ

omit [CompleteSpace H] in
theorem signedJ_embed (s : ℕ → Bool) : IsEmbed (B.signedTower s).V (signedJ (J := J) s) where
  comp n v := by
    have hd : 1 ≤ (B.step n (B.level n)).d :=
      (by decide : 1 ≤ 2).trans (B.step n (B.level n)).hd
    exact (congrArg (fun w : (B.level (n+1)).K => J (n+1) w)
      (nextCoordinates_embed hd (s n) (B.coordinates s n) v)).trans (hJ.comp n (B.coordinates s n v))
  dense x δ hδ := by
    obtain ⟨N,hN⟩ := hJ.dense x δ hδ
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨v,hv⟩ := hN n hn
    refine ⟨(B.coordinates s n).symm v,?_⟩
    change ‖x - J n ((B.coordinates s n) ((B.coordinates s n).symm v))‖ ≤ δ
    exact ((congrArg (fun u : (B.level n).K => ‖x - J n u‖) ((B.coordinates s n).apply_symm_apply v)).trans_le hv)

def twistedLocal (n : ℕ) (s : ℕ → Bool) : B.Mat n →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (localHom hJ n).comp (B.coordinates s n).conjStarAlgEquiv.toStarAlgHom

theorem twistedLocal_continuous (n : ℕ) (A : B.Mat n) :
    Continuous (fun s => twistedLocal hJ n s A) := by
  let pad (f : Fin n → Bool) (j : ℕ) := if h : j < n then f ⟨j,h⟩ else false
  have hc : Continuous (fun f : Fin n → Bool => twistedLocal hJ n (pad f) A) :=
    continuous_of_discreteTopology
  have hr : Continuous (fun s : ℕ → Bool => fun i : Fin n => s i) := continuous_pi fun i => continuous_apply i.val
  apply (hc.comp hr).congr
  intro s
  change localHom hJ n ((B.coordinates (pad (fun i : Fin n => s i)) n).conjStarAlgEquiv A) = _
  rw [B.coordinates_prefix (t := s) n (by intro j hj; simp [pad,hj])]
  rfl

def sectionHom (n : ℕ) : B.Mat n →⋆ₐ[ℂ] ((ℕ → Bool) →ᵇ (H →L[ℂ] H)) where
  toFun A := BoundedContinuousFunction.ofNormedAddCommGroup _ (twistedLocal_continuous hJ n A) ‖A‖
    (fun s => NonUnitalStarAlgHom.norm_apply_le (twistedLocal hJ n s) A)
  map_one' := BoundedContinuousFunction.ext fun s => map_one (twistedLocal hJ n s)
  map_zero' := BoundedContinuousFunction.ext fun s => map_zero (twistedLocal hJ n s)
  map_add' A C := BoundedContinuousFunction.ext fun s => map_add (twistedLocal hJ n s) A C
  map_mul' A C := BoundedContinuousFunction.ext fun s => map_mul (twistedLocal hJ n s) A C
  commutes' c := BoundedContinuousFunction.ext fun s => (twistedLocal hJ n s).commutes c
  map_star' A := BoundedContinuousFunction.ext fun s => map_star (twistedLocal hJ n s) A

theorem sectionHom_apply (n : ℕ) (A : B.Mat n) (s : ℕ → Bool) : sectionHom hJ n A s =
    (matrixRepresentation hJ).map n ((B.coordinates s n).conjStarAlgEquiv A) := rfl

theorem sectionHom_action (n : ℕ) (A : B.Mat n) (s : ℕ → Bool) (v : (B.level n).K) :
    sectionHom hJ n A s (signedJ (J := J) s n v) = signedJ (J := J) s n (A v) := by
  change (matrixRepresentation hJ).map n ((B.coordinates s n).conjStarAlgEquiv A)
    (J n (B.coordinates s n v)) = J n (B.coordinates s n (A v))
  rw [matrixRepresentation_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- Simultaneously represent the local matrix chain by norm-continuous operator
fields over the Cantor sign space. All fibers share the positive realization. -/
def sectionRepresentation : MatrixRepresentation B ((ℕ → Bool) →ᵇ (H →L[ℂ] H)) where
  map := sectionHom hJ
  compatible n A := by
    apply BoundedContinuousFunction.ext
    intro s
    change (matrixRepresentation hJ).map (n+1)
      ((B.coordinates s (n+1)).conjStarAlgEquiv (lift _ A)) =
      (matrixRepresentation hJ).map n ((B.coordinates s n).conjStarAlgEquiv A)
    rw [← (matrixRepresentation hJ).compatible n ((B.coordinates s n).conjStarAlgEquiv A)]
    apply congrArg ((matrixRepresentation hJ).map (n+1))
    apply ContinuousLinearMap.ext
    intro v
    let u := (B.coordinates s (n+1)).symm v
    have h := nextCoordinates_lift (d := (B.step n (B.level n)).d) (s n) (B.coordinates s n) A u
    change B.coordinates s (n+1) (lift _ A u) = lift _ ((B.coordinates s n).conjStarAlgEquiv A) v
    exact h.trans (congrArg (fun w => lift (B.step n (B.level n)).d ((B.coordinates s n).conjStarAlgEquiv A) w)
      ((B.coordinates s (n+1)).apply_symm_apply v))

omit hJ

/-- Point evaluation of a bounded continuous operator field is a unital
star homomorphism. -/
def evaluate (s : ℕ → Bool) : ((ℕ → Bool) →ᵇ (H →L[ℂ] H)) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun f := f s
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

include hJ

def fiberRepresentation (s : ℕ → Bool) : MatrixRepresentation B (H →L[ℂ] H) where
  map n := (evaluate s).comp ((sectionRepresentation hJ).map n)
  compatible n A := congrArg (fun f : (ℕ → Bool) →ᵇ (H →L[ℂ] H) => f s)
    ((sectionRepresentation hJ).compatible n A)

theorem sectionHom_isometric (n : ℕ) (A : B.Mat n) : ‖sectionHom hJ n A‖ = ‖A‖ := by
  apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let s : ℕ → Bool := fun _ => false
  let I := signedJ (J := J) s n
  calc
    ‖A v‖ = ‖I (A v)‖ := (I.norm_map _).symm
    _ = ‖sectionHom hJ n A s (I v)‖ := congrArg norm (sectionHom_action hJ n A s v).symm
    _ ≤ ‖sectionHom hJ n A s‖ * ‖I v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖sectionHom hJ n A‖ * ‖v‖ := by
      rw [I.norm_map v]
      exact mul_le_mul_of_nonneg_right ((sectionHom hJ n A).norm_coe_le_norm s) (norm_nonneg v)

end Tolerance

/-- The norm-closed algebra generated by all finite levels of a representation. -/
def MatrixRepresentation.localClosure {B : Tolerance} {A : Type*} [CStarAlgebra A]
    (π : MatrixRepresentation B A) : StarSubalgebra ℂ A :=
  (⨆ n, (π.map n).range).topologicalClosure

/-- Norm-closed star generation by the limit inside the represented algebra. -/
def MatrixRepresentation.Generates {B : Tolerance} {A : Type*} [CStarAlgebra A]
    (π : MatrixRepresentation B A) (a : A) : Prop :=
  StarAlgebra.elemental ℂ a = π.localClosure

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
/-- Construct the common generator on a specified positive tower embedding,
so subsequent coordinate and factor identifications can use the same representation. -/
theorem common_field_on
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J) :
    let B := fastBudget generationBudget
    let π := Tolerance.sectionRepresentation (B := B) (J := J) hJ
    ∃ a : (ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2),
    (∀ n (A : B.Mat n), ‖π.map n A‖ = ‖A‖) ∧
      Tendsto π.stage atTop (𝓝 a) ∧ ‖a‖ ≤ 1 ∧ spectralRadius ℂ a = 0 ∧
      π.Generates a ∧
      ∀ s : ℕ → Bool, ∀ M : Submodule ℂ IspMinimal.ℓ2, IsClosed (M : Set IspMinimal.ℓ2) →
        (∀ x ∈ M, a s x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  let _ : Nontrivial IspMinimal.ℓ2 := by
    refine ⟨⟨lp.single 2 (0 : ℕ) (1 : ℂ), 0, fun h => (one_ne_zero : (1 : ℂ) ≠ 0) ?_⟩⟩
    have h0 := congrArg (fun v : IspMinimal.ℓ2 => v 0) h
    change (lp.single 2 (0 : ℕ) (1 : ℂ) : IspMinimal.ℓ2) 0 = 0 at h0
    rwa [lp.single_apply_self] at h0
  let _ : Nontrivial ((ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2)) := by
    refine ⟨⟨0,1,fun h => (zero_ne_one : (0 : IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2) ≠ 1) ?_⟩⟩
    exact congrArg (fun f : (ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2) => f (fun _ => false)) h
  let B := fastBudget generationBudget
  let π := Tolerance.sectionRepresentation (B := B) (J := J) hJ
  obtain ⟨a,hl,hc,hq,ht⟩ := MatrixRepresentation.exists_fast_norm_limit generationBudget π
  refine ⟨a,Tolerance.sectionHom_isometric hJ,hl,hc,hq,π.elemental_eq_localClosure hl hc ht,?_⟩
  intro s
  let ρ := Tolerance.fiberRepresentation (B := B) (J := J) hJ s
  let Js := Tolerance.signedJ (J := J) s
  have hj := Tolerance.signedJ_embed (B := B) (J := J) hJ s
  have ha := ρ.isLimit_of_matrix_action Js hj (fun n v => Tolerance.sectionHom_action hJ n _ s v)
    ((a.norm_coe_le_norm s).trans hc) (fun n => ((a - π.stage n).norm_coe_le_norm s).trans (ht n))
  exact (B.signedTower s).no_invariant_subspace Js hj (a s) ha


/-- The same norm-continuous operator field generates the dyadic matrix limit
and has trivial closed invariant-subspace lattice in every fiber. -/
theorem exists_common_field :
    let B := fastBudget generationBudget
    ∃ (π : MatrixRepresentation B ((ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2)))
      (a : (ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2)),
      (∀ n (A : B.Mat n), ‖π.map n A‖ = ‖A‖) ∧
      Tendsto π.stage atTop (𝓝 a) ∧ ‖a‖ ≤ 1 ∧ spectralRadius ℂ a = 0 ∧
      π.Generates a ∧
      ∀ s : ℕ → Bool, ∀ M : Submodule ℂ IspMinimal.ℓ2, IsClosed (M : Set IspMinimal.ℓ2) →
        (∀ x ∈ M, a s x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  let B := fastBudget generationBudget
  let tower := B.signedTower (fun _ => false)
  obtain ⟨J,hJ⟩ := exists_embed tower.K tower.V tower.rank_lt
  obtain ⟨a,ha⟩ := common_field_on (J := J) hJ
  exact ⟨Tolerance.sectionRepresentation (B := B) (J := J) hJ,a,ha⟩

end
end InvariantProjections
