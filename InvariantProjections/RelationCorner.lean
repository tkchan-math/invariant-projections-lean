import InvariantProjections.TailFlips
import InvariantProjections.FactorCenter

namespace InvariantProjections
namespace TailFlips
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Parametrization of one graph in the finite-flip relation, with base on the right. -/
def orbitGraph (g : group) (x : Signs) : Signs × Signs := (g • x, x)

theorem measurable_orbitGraph (g : group) : Measurable (orbitGraph g) :=
  (measurable_action g).prodMk measurable_id

/-- Right counting measure on the finite-flip relation, extended by zero to
the ambient product. Each orbit point is counted once because the action is free. -/
def rightCounting (μ : Measure Signs) : Measure (Signs × Signs) :=
  Measure.sum fun g : group => μ.map (orbitGraph g)

theorem flip_action_free (x : Signs) : Function.Injective fun g : group => g • x := by
  intro g h he
  obtain ⟨s,hs⟩ := g.property
  obtain ⟨t,ht⟩ := h.property
  change g.val x = h.val x at he
  rw [← hs, ← ht] at he
  have st : s = t := by
    ext n
    have eq := congrFun he n
    change (if n ∈ s then !(x n) else x n) = (if n ∈ t then !(x n) else x n) at eq
    by_cases a : n ∈ s <;> by_cases b : n ∈ t <;> cases hx : x n <;> simp_all
  exact Subtype.ext (hs.symm.trans (st ▸ ht))

private theorem rightCounting_null_iff (μ : Measure Signs) {s : Set (Signs × Signs)}
    (hs : MeasurableSet s) : rightCounting μ s = 0 ↔ ∀ g : group, μ (orbitGraph g ⁻¹' s) = 0 := by
  simp only [rightCounting, Measure.sum_apply_eq_zero, Measure.map_apply (measurable_orbitGraph _) hs]

/-- Null sets of left-coordinate and right-coordinate multipliers agree with
the base null sets under quasi-invariance. -/
theorem rightCounting_coordinate_null (μ : Measure Signs)
    (hn : ∀ g : group, Measure.QuasiMeasurePreserving (fun x : Signs => g • x) μ μ)
    {Y : Set Signs} (hY : MeasurableSet Y) :
    (rightCounting μ (Prod.fst ⁻¹' Y) = 0 ↔ μ Y = 0) ∧
    (rightCounting μ (Prod.snd ⁻¹' Y) = 0 ↔ μ Y = 0) := by
  rw [rightCounting_null_iff μ (hY.preimage measurable_fst),
    rightCounting_null_iff μ (hY.preimage measurable_snd)]
  constructor
  · constructor
    · intro h
      simpa only [orbitGraph, Set.preimage_preimage, Function.comp_def, one_smul, Set.preimage_id'] using h 1
    · intro h g
      exact (hn g).preimage_null h
  · exact ⟨fun h => h 1, fun h _ => h⟩

/-- On the two-sided restriction, the right-counting measure is the sum over
the restricted flip graphs, with the base restricted to the domain of each partial flip. -/
theorem rightCounting_restrict_square (μ : Measure Signs) {Y : Set Signs} (hY : MeasurableSet Y) :
    (rightCounting μ).restrict (Y ×ˢ Y) =
      Measure.sum fun g : group => (μ.restrict {x | g • x ∈ Y ∧ x ∈ Y}).map (orbitGraph g) := by
  unfold rightCounting
  rw [Measure.restrict_sum _ (hY.prod hY)]
  exact congrArg Measure.sum (funext fun g => Measure.restrict_map (measurable_orbitGraph g) (hY.prod hY))

/-- Absolute continuity of base measures passes to their right-counting measures. -/
theorem rightCounting_absolutelyContinuous {η ν : Measure Signs} (h : η ≪ ν) :
    rightCounting η ≪ rightCounting ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  exact (rightCounting_null_iff η hs).mpr
    (fun g => h ((rightCounting_null_iff ν hs).mp hz g))

/-- Once both coordinates lie in the set, restricting the base again leaves
the graph measure unchanged. -/
theorem rightCounting_restrict_base (ν : Measure Signs) {Y : Set Signs} (hY : MeasurableSet Y) :
    (rightCounting (ν.restrict Y)).restrict (Y ×ˢ Y) = (rightCounting ν).restrict (Y ×ˢ Y) := by
  rw [rightCounting_restrict_square _ hY, rightCounting_restrict_square _ hY]
  apply congrArg Measure.sum
  funext g
  rw [Measure.restrict_restrict_of_subset (show {x : Signs | g • x ∈ Y ∧ x ∈ Y} ⊆ Y from
    fun _ hx => hx.2)]

/-- The equivalence of measures produced by saturation passes to the two
actual right-counting measures on the restricted relation. -/
theorem restricted_counting_equivalent {η ν : Measure Signs} {Y : Set Signs} (hY : MeasurableSet Y)
    (h₁ : η ≪ ν.restrict Y) (h₂ : ν.restrict Y ≪ η) :
    (rightCounting η).restrict (Y ×ˢ Y) ≪ (rightCounting ν).restrict (Y ×ˢ Y) ∧
    (rightCounting ν).restrict (Y ×ˢ Y) ≪ (rightCounting η).restrict (Y ×ˢ Y) := by
  rw [← rightCounting_restrict_base ν hY]
  exact ⟨(rightCounting_absolutelyContinuous h₁).restrict _, (rightCounting_absolutelyContinuous h₂).restrict _⟩

/-- The diagonal over a positive-measure subset gives a nonzero vector in
the doubly restricted regular Hilbert space. -/
theorem rightCounting_diagonal (μ : Measure Signs) {Y : Set Signs} (hY : MeasurableSet Y) :
    rightCounting μ {z | z.1 = z.2 ∧ z.2 ∈ Y} = μ Y := by
  let D : Set (Signs × Signs) := {z | z.1 = z.2 ∧ z.2 ∈ Y}
  have hD : MeasurableSet D := (measurableSet_eq_fun measurable_fst measurable_snd).inter
    (hY.preimage measurable_snd)
  change rightCounting μ D = _
  rw [rightCounting, Measure.sum_apply _ hD, tsum_eq_single (1 : group)]
  · rw [Measure.map_apply (measurable_orbitGraph _) hD]
    congr 1
    ext x
    change (1 : group) • x = x ∧ x ∈ Y ↔ x ∈ Y
    simp
  · intro g hg
    rw [Measure.map_apply (measurable_orbitGraph _) hD]
    have empty : orbitGraph g ⁻¹' D = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hg (flip_action_free x ((show g • x = x from hx.1).trans (one_smul group x).symm))
    rw [empty, measure_empty]

/-- Pointwise compression of an untwisted left graph operator. The square
restriction is respected, and extending a function by zero gives precisely
the restricted graph action. -/
theorem compressed_graph_action (g : group) (Y : Set Signs) (f : Signs × Signs → ℂ)
    (z : Signs × Signs) :
    (Y ×ˢ Y).indicator (fun w =>
      (Y ×ˢ Y).indicator f (g⁻¹ • w.1, w.2)) z =
      {w : Signs × Signs | w.1 ∈ Y ∧ g⁻¹ • w.1 ∈ Y ∧ w.2 ∈ Y}.indicator
        (fun w => f (g⁻¹ • w.1, w.2)) z := by
  classical
  by_cases a : z.1 ∈ Y <;> by_cases b : z.2 ∈ Y <;> by_cases c : g⁻¹ • z.1 ∈ Y <;>
    simp [Set.indicator, Set.mem_prod, a, b, c]

/-- Compression of a finite sum of weighted graphs keeps precisely the
edges whose two left endpoints lie in the restricted set. In particular a
weight on a restricted graph can be extended by zero on the original graph. -/
theorem compressed_weighted_flips (F : Finset group) (weight : group → Signs → ℂ)
    (Y : Set Signs) (ξ : Signs × Signs → ℂ) (z : Signs × Signs) :
    (Y ×ˢ Y).indicator (fun a => ∑ g ∈ F,
      weight g a.1 * (Y ×ˢ Y).indicator ξ (g⁻¹ • a.1, a.2)) z =
    (Y ×ˢ Y).indicator (fun a => ∑ g ∈ F,
      (Y ∩ ((fun x : Signs => g⁻¹ • x) ⁻¹' Y)).indicator (weight g) a.1 *
        ξ (g⁻¹ • a.1, a.2)) z := by
  classical
  by_cases hz : z ∈ Y ×ˢ Y
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : g⁻¹ • z.1 ∈ Y <;>
      simp [Set.indicator, Set.mem_prod, hz.1, hz.2, h]
  · simp only [Set.indicator_of_notMem hz]

/-- Every weight on a restricted partial flip lifts to a weight on the
ambient flip by extending by zero. Conversely, cutting an ambient weight
to those endpoints gives exactly this extension of its restriction. -/
theorem restricted_flip_weight_range (g : group) (Y : Set Signs) :
    let E := Y ∩ ((fun x : Signs => g⁻¹ • x) ⁻¹' Y)
    Set.range (fun w : Signs → ℂ => E.indicator w) =
      {v : Signs → ℂ | ∀ x ∉ E, v x = 0} := by
  classical
  intro E
  ext v
  constructor
  · rintro ⟨w,rfl⟩ x hx
    exact Set.indicator_of_notMem hx _
  · intro hv
    refine ⟨v,?_⟩
    funext x
    by_cases h : x ∈ E
    · exact Set.indicator_of_mem h _
    · exact (Set.indicator_of_notMem h _).trans (hv x h).symm

end
end TailFlips

open ContinuousLinearMap

/-- In a factor, a nonzero right-coordinate projection in the commutant
detects every operator of the left algebra. This gives faithfulness on
the doubly restricted space in the relation-corner argument. -/
theorem faithful_on_commutant_range {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (factor : HasScalarCenter M)
    {r : H →L[ℂ] H} (hr : r ∈ M.commutant) (nonzero : r ≠ 0)
    {A : H →L[ℂ] H} (hA : A ∈ M) (zero : A * r = 0) : A = 0 := by
  classical
  let S : Set H := {x | ∃ C ∈ M.commutant, ∃ y, x = C (r y)}
  let V := Submodule.span ℂ S
  let D := V.topologicalClosure
  let _ : CompleteSpace D := V.isClosed_topologicalClosure.completeSpace_coe
  let P := D.starProjection
  have inv (C : H →L[ℂ] H) (h : ∀ x ∈ S, C x ∈ S) :
      D ∈ Module.End.invtSubmodule C.toLinearMap := by
    apply Submodule.topologicalClosure_mem_invtSubmodule
    have incl : V ≤ V.comap C.toLinearMap :=
      Submodule.span_le.mpr (fun x hx => Submodule.subset_span (h x hx))
    exact fun _ hx => incl hx
  have leftInv (T : H →L[ℂ] H) (hT : T ∈ M) :
      D ∈ Module.End.invtSubmodule T.toLinearMap := by
    apply inv
    rintro _ ⟨C,hC,y,rfl⟩
    refine ⟨C,hC,T y,?_⟩
    have comm (B : H →L[ℂ] H) (hB : B ∈ M.commutant) (v : H) : T (B v) = B (T v) :=
      congrArg (fun X : H →L[ℂ] H => X v) ((VonNeumannAlgebra.mem_commutant_iff.mp hB) T hT)
    rw [comm C hC,comm r hr]
  have rightInv (T : H →L[ℂ] H) (hT : T ∈ M.commutant) :
      D ∈ Module.End.invtSubmodule T.toLinearMap := by
    apply inv
    rintro _ ⟨C,hC,y,rfl⟩
    exact ⟨T*C,M.commutant.mul_mem hT hC,y,rfl⟩
  have mem : P ∈ M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr
    rw [show P.range = D from D.range_starProjection]
    exact rightInv
  have central (T : H →L[ℂ] H) (hT : T ∈ M) : Commute P T := by
    apply ContinuousLinearMap.ext
    intro x
    change D.starProjection (T x) = T (D.starProjection x)
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact leftInv T hT (D.starProjection_apply_mem x)
    · rw [← map_sub]
      exact orthogonal_mem_invtSubmodule (leftInv (star T) (M.star_mem' hT))
        (D.sub_starProjection_mem_orthogonal x)
  have fixes (y : H) : P (r y) = r y :=
    D.starProjection_eq_self_iff.mpr (V.le_topologicalClosure
      (Submodule.subset_span (show r y ∈ S from ⟨1,M.commutant.one_mem,y,rfl⟩)))
  obtain ⟨c,hc⟩ := factor P mem central
  have one : c = 1 := by
    by_contra ne
    apply nonzero
    apply ContinuousLinearMap.ext
    intro y
    have eq := fixes y
    rw [hc] at eq
    change c • r y = r y at eq
    have h : (c-1) • r y = 0 := by rw [sub_smul,one_smul,eq,sub_self]
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)
  have killed : D ≤ A.ker := by
    apply V.topologicalClosure_minimal _ A.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨C,hC,y,rfl⟩
    change A (C (r y)) = 0
    have eq := congrArg (fun X : H →L[ℂ] H => X (r y))
      ((VonNeumannAlgebra.mem_commutant_iff.mp hC) A hA)
    have hy : A (r y) = 0 := congrArg (fun X : H →L[ℂ] H => X y) zero
    exact eq.trans ((congrArg C hy).trans (map_zero C))
  apply ContinuousLinearMap.ext
  intro x
  apply killed
  apply D.starProjection_eq_self_iff.mp
  change P x = x
  rw [hc,one,one_smul]
  rfl

/-- Two corner operators agreeing after restriction to both coordinates
agree as elements of the original corner. The assumptions that the operators
are right supported by the left-coordinate projection encode corner membership. -/
theorem relation_corner_restriction_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (factor : HasScalarCenter M)
    {p r A B : H →L[ℂ] H} (hr : r ∈ M.commutant) (nonzero : r ≠ 0)
    (hA : A ∈ M) (hB : B ∈ M) (ap : A * p = A) (bp : B * p = B)
    (same : A * (p * r) = B * (p * r)) : A = B := by
  rw [← mul_assoc, ← mul_assoc, ap, bp] at same
  apply sub_eq_zero.mp
  apply faithful_on_commutant_range M factor hr nonzero (M.toStarSubalgebra.sub_mem hA hB)
  rw [sub_mul,same,sub_self]

end InvariantProjections
