import InvariantProjections.Bicommutant
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace InvariantProjections
open ContinuousLinearMap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev PairSpace (H : Type*) := WithLp 2 (H × H)

private noncomputable def pairAction (A : H →L[ℂ] H) : PairSpace H →L[ℂ] PairSpace H :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  e.symm.toContinuousLinearMap.comp ((A.prodMap A).comp e.toContinuousLinearMap)

private theorem pairAction_adjoint (A : H →L[ℂ] H) :
    (pairAction A).adjoint = pairAction A.adjoint := by
  symm
  apply (eq_adjoint_iff _ _).mpr
  intro x y
  change ⟪A.adjoint x.fst, y.fst⟫_ℂ + ⟪A.adjoint x.snd, y.snd⟫_ℂ =
    ⟪x.fst, A y.fst⟫_ℂ + ⟪x.snd, A y.snd⟫_ℂ
  rw [adjoint_inner_left, adjoint_inner_left]

set_option maxHeartbeats 1200000 in
/-- Every operator in the double commutant can be strongly approximated
on a given pair of vectors simultaneously by the original star algebra.
This two-vector form suffices to extend tracial vector identities. -/
theorem pair_mem_orbit_closure (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ bicommutant S) (x y : H) :
    (T x, T y) ∈ closure (Set.range fun A : S => ((A : H →L[ℂ] H) x, (A : H →L[ℂ] H) y)) := by
  let v := WithLp.toLp 2 (x, y)
  let eval : S →ₗ[ℂ] PairSpace H :=
    { toFun := fun A => pairAction (A : H →L[ℂ] H) v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let D := eval.range.topologicalClosure
  let _ : CompleteSpace D := eval.range.isClosed_topologicalClosure.completeSpace_coe
  let P := D.starProjection
  have inv (A : H →L[ℂ] H) (hA : A ∈ S) : D ∈ Module.End.invtSubmodule (pairAction A).toLinearMap := by
    apply Submodule.topologicalClosure_mem_invtSubmodule
    rintro _ ⟨B, rfl⟩
    refine ⟨(⟨A, hA⟩ : S) * B, ?_⟩
    rfl
  have commutes (A : H →L[ℂ] H) (hA : A ∈ S) (z : PairSpace H) :
      P (pairAction A z) = pairAction A (P z) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact inv A hA (D.starProjection_apply_mem z)
    · rw [← map_sub]
      have hAdj : D ∈ Module.End.invtSubmodule (pairAction A).adjoint.toLinearMap := by
        rw [pairAction_adjoint]
        exact inv (star A) (star_mem hA)
      exact orthogonal_mem_invtSubmodule hAdj (D.sub_starProjection_mem_orthogonal z)
  let c := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  let ins (b : Bool) : H →L[ℂ] PairSpace H :=
    c.symm.toContinuousLinearMap.comp (if b then inr ℂ H H else inl ℂ H H)
  let out (b : Bool) := if b then WithLp.sndL 2 ℂ H H else WithLp.fstL 2 ℂ H H
  have input (b : Bool) (A : H →L[ℂ] H) (z : H) :
      ins b (A z) = pairAction A (ins b z) := by
    cases b <;> apply c.injective <;> apply Prod.ext <;>
      simp [ins, c, pairAction]
  have output (b : Bool) (A : H →L[ℂ] H) (z : PairSpace H) :
      out b (pairAction A z) = A (out b z) := by cases b <;> rfl
  have entry (i j : Bool) :
      (out i).comp (P.comp (ins j)) ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
    intro A hA
    apply ContinuousLinearMap.ext
    intro z
    change A (out i (P (ins j z))) = out i (P (ins j (A z)))
    rw [input, commutes A hA, output]
  rw [← SetLike.mem_coe, coe_bicommutant] at hT
  have block (i j : Bool) (z : H) : out i (P (ins j (T z))) = T (out i (P (ins j z))) :=
    congrArg (fun C : H →L[ℂ] H => C z) (hT _ (entry i j))
  have split (u w : H) : ins false u + ins true w = WithLp.toLp 2 (u,w) := by
    apply c.injective
    change (u,0) + (0,w) = (u,w)
    simp
  have component (i : Bool) :
      out i (P (pairAction T v)) = out i (pairAction T (P v)) := by
    change out i (P (WithLp.toLp 2 (T x,T y))) = _
    rw [← split, map_add, map_add, block, block, ← map_add, ← map_add, ← map_add, split]
    exact (output i T (P v)).symm
  have Pv : P v = v := D.starProjection_eq_self_iff.mpr
    (eval.range.le_topologicalClosure ⟨1, rfl⟩)
  have fixed : P (pairAction T v) = pairAction T v := by
    apply c.injective
    apply Prod.ext
    · exact (component false).trans (congrArg (fun w => out false (pairAction T w)) Pv)
    · exact (component true).trans (congrArg (fun w => out true (pairAction T w)) Pv)
  have hd : pairAction T v ∈ D := D.starProjection_eq_self_iff.mp fixed
  let R := Set.range fun A : S => ((A : H →L[ℂ] H) x, (A : H →L[ℂ] H) y)
  have subset : (eval.range : Set (PairSpace H)) ⊆ c ⁻¹' closure R := by
    rintro _ ⟨A,rfl⟩
    exact subset_closure ⟨A,rfl⟩
  exact closure_minimal subset (isClosed_closure.preimage c.continuous) hd

/-- A vector functional tracial on a unital star algebra extends as a trace
on its bicommutant. Two-vector approximation gives separate continuity for
each of the two factors in the trace identity. -/
theorem compressed_trace_on_bicommutant (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (Ω : H) (Q : H →L[ℂ] H)
    (traceS : ∀ A ∈ S, ∀ B ∈ S, ⟪Ω, A (Q (B Ω))⟫_ℂ = ⟪Ω, B (Q (A Ω))⟫_ℂ) :
    ∀ A ∈ bicommutant S, ∀ B ∈ bicommutant S,
      ⟪Ω, A (Q (B Ω))⟫_ℂ = ⟪Ω, B (Q (A Ω))⟫_ℂ := by
  have extend (A : H →L[ℂ] H) (h : ∀ B ∈ S, ⟪Ω, A (Q (B Ω))⟫_ℂ = ⟪Ω, B (Q (A Ω))⟫_ℂ)
      (T : H →L[ℂ] H) (hT : T ∈ bicommutant S) :
      ⟪Ω, A (Q (T Ω))⟫_ℂ = ⟪Ω, T (Q (A Ω))⟫_ℂ := by
    let E : Set (H × H) := {z | ⟪Ω, A (Q z.1)⟫_ℂ = ⟪Ω, z.2⟫_ℂ}
    have closed : IsClosed E := isClosed_eq
      (continuous_const.inner (A.continuous.comp (Q.continuous.comp continuous_fst)))
      (continuous_const.inner continuous_snd)
    apply closure_minimal (t := E) _ closed (pair_mem_orbit_closure S hT Ω (Q (A Ω)))
    rintro _ ⟨B,rfl⟩
    exact h B B.property
  intro A hA B hB
  exact (extend B (fun C hC => (extend C (traceS C hC) B hB).symm) A hA).symm

/-- A tracial vector functional on a unital star algebra is tracial on its double commutant. -/
theorem vector_trace_on_bicommutant (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H)
    (traceS : ∀ A ∈ S, ∀ B ∈ S, ⟪Ω, A (B Ω)⟫_ℂ = ⟪Ω, B (A Ω)⟫_ℂ) :
    ∀ A ∈ bicommutant S, ∀ B ∈ bicommutant S, ⟪Ω, A (B Ω)⟫_ℂ = ⟪Ω, B (A Ω)⟫_ℂ :=
  compressed_trace_on_bicommutant S Ω 1 traceS

/-- Finiteness of a projection in the ambient algebra, expressed using isometries
in its corner. The projection itself is the identity of that corner. -/
def IsFiniteProjectionIn (M : VonNeumannAlgebra H) (Q : H →L[ℂ] H) : Prop :=
  Q ∈ M ∧ IsStarProjection Q ∧
    ∀ V ∈ M, Q * V = V → V * Q = V → star V * V = Q → V * star V = Q

/-- A cyclic vector fixed by a projection and tracial on its corner makes the
projection finite. Cyclicity is for the full represented algebra. -/
theorem finite_projection_of_compressed_trace (M : VonNeumannAlgebra H) (Ω : H)
    (Q : H →L[ℂ] H) (hQ : Q ∈ M) (proj : IsStarProjection Q) (fixes : Q Ω = Ω)
    (cyclic : DenseRange fun A : M => (A : H →L[ℂ] H) Ω)
    (trace : ∀ A ∈ M, ∀ B ∈ M, ⟪Ω, A (Q (B Ω))⟫_ℂ = ⟪Ω, B (Q (A Ω))⟫_ℂ) :
    IsFiniteProjectionIn M Q := by
  refine ⟨hQ,proj,?_⟩
  intro V hV left right initial
  let P := V * star V
  have leftP : Q * P = P := by change Q * (V * star V) = _; rw [← mul_assoc,left]
  have projP : IsStarProjection P := isStarProjection_iff'.mpr ⟨by
    change (V * star V) * (V * star V) = _
    rw [mul_assoc, ← mul_assoc (star V) V, initial, ← mul_assoc,right], by simp [P]⟩
  let D := Q - P
  have projD : IsStarProjection D := projP.sub_of_mul_eq_right proj leftP
  have hD : D ∈ M := M.toStarSubalgebra.sub_mem hQ (M.mul_mem hV (M.star_mem' hV))
  have leftD : Q * D = D := by change Q * (Q - P) = _; rw [mul_sub,proj.isIdempotentElem.eq,leftP]
  have rightD : D * Q = D := by
    simpa only [star_mul, projD.isSelfAdjoint.star_eq, proj.isSelfAdjoint.star_eq] using congrArg star leftD
  have traceV := trace V hV (star V) (M.star_mem' hV)
  have val : ⟪Ω,P Ω⟫_ℂ = ⟪Ω, Ω⟫_ℂ := by
    change ⟪Ω, ((V * Q) * star V) Ω⟫_ℂ = ⟪Ω, (star V * (Q * V)) Ω⟫_ℂ at traceV
    rwa [right,left,initial,fixes] at traceV
  have Dzero : D Ω = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      _ = ⟪Ω, (star D * D) Ω⟫_ℂ := (adjoint_inner_right D Ω (D Ω)).symm
      _ = ⟪Ω,D Ω⟫_ℂ := by rw [projD.isSelfAdjoint.star_eq,projD.isIdempotentElem.eq]
      _ = 0 := by change ⟪Ω, Q Ω - P Ω⟫_ℂ = 0; rw [inner_sub_right,fixes,val,sub_self]
  have vanishes (A : M) : D ((A : H →L[ℂ] H) Ω) = 0 := by
    let a := (A : H →L[ℂ] H)
    have h := trace (star a * D) (M.mul_mem (M.star_mem' A.property) hD) a A.property
    change ⟪Ω, (star a * (D * Q)) (a Ω)⟫_ℂ = ⟪Ω, a (Q (star a (D Ω)))⟫_ℂ at h
    rw [rightD,Dzero,map_zero,map_zero,map_zero,inner_zero_right] at h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      _ = ⟪a Ω, (star D * D) (a Ω)⟫_ℂ := (adjoint_inner_right D (a Ω) (D (a Ω))).symm
      _ = ⟪Ω, (star a * D) (a Ω)⟫_ℂ := by
        rw [projD.isSelfAdjoint.star_eq,projD.isIdempotentElem.eq]
        exact (adjoint_inner_right a Ω (D (a Ω))).symm
      _ = 0 := h
  have hzero : D = 0 := ContinuousLinearMap.ext fun x => cyclic.induction_on
    (p := fun z => D z = 0) x (isClosed_eq D.continuous continuous_const) vanishes
  exact (sub_eq_zero.mp hzero).symm

/-- A vector cyclic for a star algebra on which it is tracial is separating
for the double commutant. Consequently its vector trace there is faithful. -/
theorem separating_of_cyclic_trace (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H)
    (cyclic : DenseRange fun A : S => (A : H →L[ℂ] H) Ω)
    (traceS : ∀ A ∈ S, ∀ B ∈ S, ⟪Ω, A (B Ω)⟫_ℂ = ⟪Ω, B (A Ω)⟫_ℂ)
    {T : H →L[ℂ] H} (hT : T ∈ bicommutant S) (zero : T Ω = 0) : T = 0 := by
  let M := bicommutant S
  have trace := vector_trace_on_bicommutant S Ω traceS
  have vanish (a : S) : T ((a : H →L[ℂ] H) Ω) = 0 := by
    let A := (a : H →L[ℂ] H)
    have hA : A ∈ M := ((bicommutant_le_iff S M).mp le_rfl) a.property
    let C := ((star A * star T) * T) * A
    have cyc := trace (star A) (M.star_mem' hA) ((star T * T) * A)
      (M.mul_mem (M.mul_mem (M.star_mem' hT) hT) hA)
    have cyc' := trace (star T * T) (M.mul_mem (M.star_mem' hT) hT) (A * star A)
      (M.mul_mem hA (M.star_mem' hA))
    have hzero : ⟪Ω, C Ω⟫_ℂ = 0 := by
      calc
        _ = ⟪Ω, (((star T * T) * A) * star A) Ω⟫_ℂ := cyc
        _ = ⟪Ω, ((A * star A) * (star T * T)) Ω⟫_ℂ := by
          simpa only [mul_apply_eq_comp, Function.comp_apply] using cyc'
        _ = 0 := by simp only [mul_apply_eq_comp, zero, map_zero, inner_zero_right]
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change ⟪Ω, A.adjoint (T.adjoint (T (A Ω)))⟫_ℂ = 0 at hzero
    simpa only [adjoint_inner_right] using hzero
  apply ContinuousLinearMap.ext
  intro x
  exact cyclic.induction_on (p := fun z => T z = 0) x (isClosed_eq T.continuous continuous_const) vanish

/-- A cyclic tracial representation of a unital star algebra has finite
von Neumann closure: every isometry in the closure is unitary. -/
theorem finite_bicommutant_of_cyclic_trace (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H)
    (cyclic : DenseRange fun A : S => (A : H →L[ℂ] H) Ω)
    (traceS : ∀ A ∈ S, ∀ B ∈ S, ⟪Ω, A (B Ω)⟫_ℂ = ⟪Ω, B (A Ω)⟫_ℂ)
    {V : H →L[ℂ] H} (hV : V ∈ bicommutant S) (isometry : star V * V = 1) :
    V * star V = 1 := by
  let M := bicommutant S
  let P := V * star V
  have hP : IsStarProjection P := isStarProjection_iff'.mpr ⟨by
    change (V * star V) * (V * star V) = _
    rw [mul_assoc, ← mul_assoc (star V) V, isometry, one_mul], by simp [P]⟩
  let D := 1 - P
  have hD : IsStarProjection D := hP.one_sub
  have mem : D ∈ M := M.toStarSubalgebra.sub_mem M.toStarSubalgebra.one_mem
    (M.mul_mem hV (M.star_mem' hV))
  have trace := vector_trace_on_bicommutant S Ω traceS V hV (star V) (M.star_mem' hV)
  have val : ⟪Ω,P Ω⟫_ℂ = ⟪Ω,Ω⟫_ℂ :=
    trace.trans (congrArg (fun A : H →L[ℂ] H => ⟪Ω,A Ω⟫_ℂ) isometry)
  have zero : D Ω = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      _ = ⟪Ω, (star D * D) Ω⟫_ℂ := (adjoint_inner_right D Ω (D Ω)).symm
      _ = ⟪Ω, D Ω⟫_ℂ := by rw [hD.isSelfAdjoint.star_eq, hD.isIdempotentElem.eq]
      _ = 0 := by
        change ⟪Ω, Ω - P Ω⟫_ℂ = 0
        rw [inner_sub_right, val, sub_self]
  exact (sub_eq_zero.mp (separating_of_cyclic_trace S Ω cyclic traceS mem zero)).symm

end InvariantProjections
