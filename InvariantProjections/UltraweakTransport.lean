import InvariantProjections.HilbertSumAmplification
import InvariantProjections.IntrinsicTransport

namespace InvariantProjections
open ContinuousLinearMap
open scoped Classical InnerProductSpace Topology
noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem coordinateDiagonal_adjoint (I : Type*) (A : H →L[ℂ] H) :
    (coordinateDiagonal I A).adjoint = coordinateDiagonal I A.adjoint := by
  symm
  apply (eq_adjoint_iff _ _).mpr
  intro x y
  apply (lp.hasSum_inner (𝕜 := ℂ) (coordinateDiagonal I A.adjoint x) y).unique
  change HasSum (fun i => ⟪A.adjoint (x i), y i⟫_ℂ) _
  simp_rw [adjoint_inner_left]
  exact lp.hasSum_inner x (coordinateDiagonal I A y)

/-- An operator commuting with the diagonal action of a star algebra also
commutes with the diagonal action of every element of its bicommutant. -/
private theorem commutes_coordinateDiagonal (I : Type*) (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ bicommutant S)
    (P : lp (fun _ : I => H) 2 →L[ℂ] lp (fun _ : I => H) 2)
    (comm : ∀ A ∈ S, ∀ z, P (coordinateDiagonal I A z) = coordinateDiagonal I A (P z)) :
    P.comp (coordinateDiagonal I T) = (coordinateDiagonal I T).comp P := by
  have entry (i j : I) : hilbertEntry i j P ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
    intro A hA
    apply ContinuousLinearMap.ext
    intro x
    change A ((P (lp.single 2 j x)) i) = (P (lp.single 2 j (A x))) i
    rw [← coordinateDiagonal_single, comm A hA]
    rfl
  rw [← SetLike.mem_coe, coe_bicommutant] at hT
  apply lp.ext_continuousLinearMap (by norm_num)
  intro j
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  change (P (coordinateDiagonal I T (lp.single 2 j x))) i = T ((P (lp.single 2 j x)) i)
  rw [coordinateDiagonal_single]
  exact congrArg (fun B : H →L[ℂ] H => B x) (hT _ (entry i j))

set_option maxHeartbeats 1200000 in
/-- Simultaneous approximation in the Hilbert-sum norm on an arbitrary
square-summable family of vectors by a single element of the star algebra. -/
theorem diagonal_mem_orbit_closure (I : Type*) (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ bicommutant S) (z : lp (fun _ : I => H) 2) :
    coordinateDiagonal I T z ∈ closure (Set.range fun A : S => coordinateDiagonal I A.val z) := by
  let eval : S →ₗ[ℂ] lp (fun _ : I => H) 2 :=
    { toFun := fun A => coordinateDiagonal I A.val z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let D := eval.range.topologicalClosure
  let _ : CompleteSpace D := eval.range.isClosed_topologicalClosure.completeSpace_coe
  let P := D.starProjection
  have inv (A : H →L[ℂ] H) (hA : A ∈ S) :
      D ∈ Module.End.invtSubmodule (coordinateDiagonal I A).toLinearMap := by
    apply Submodule.topologicalClosure_mem_invtSubmodule
    rintro _ ⟨B, rfl⟩
    exact ⟨(⟨A,hA⟩ : S) * B, rfl⟩
  have comm (A : H →L[ℂ] H) (hA : A ∈ S) (w : lp (fun _ : I => H) 2) :
      P (coordinateDiagonal I A w) = coordinateDiagonal I A (P w) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact inv A hA (D.starProjection_apply_mem w)
    · rw [← map_sub]
      have adj : D ∈ Module.End.invtSubmodule (coordinateDiagonal I A).adjoint.toLinearMap := by
        rw [coordinateDiagonal_adjoint]
        exact inv (star A) (star_mem hA)
      exact orthogonal_mem_invtSubmodule adj (D.sub_starProjection_mem_orthogonal w)
  have hz : P z = z := D.starProjection_eq_self_iff.mpr (eval.range.le_topologicalClosure ⟨1,rfl⟩)
  have fix : P (coordinateDiagonal I T z) = coordinateDiagonal I T z :=
    (congrArg (fun B : lp (fun _ : I => H) 2 →L[ℂ] lp (fun _ : I => H) 2 => B z)
      (commutes_coordinateDiagonal I S hT P comm)).trans (congrArg (coordinateDiagonal I T) hz)
  exact D.starProjection_eq_self_iff.mp fix

private def diagonalHom (I : Type*) :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (lp (fun _ : I => H) 2 →L[ℂ] lp (fun _ : I => H) 2) where
  toFun := coordinateDiagonal I
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' A := (coordinateDiagonal_adjoint I A).symm

private theorem diagonal_mem_bicommutant (I : Type*) (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ bicommutant S) :
    coordinateDiagonal I T ∈ bicommutant (S.map (diagonalHom I)) := by
  rw [← SetLike.mem_coe, coe_bicommutant]
  intro P hP
  apply commutes_coordinateDiagonal I S hT
  intro A hA z
  exact congrArg (fun B : lp (fun _ : I => H) 2 →L[ℂ] lp (fun _ : I => H) 2 => B z)
    (hP (coordinateDiagonal I A) ⟨A,hA,rfl⟩).symm

private abbrev Sequences (H : Type*) [NormedAddCommGroup H] := lp (fun _ : ℕ => H) 2

private def ultraweakCoefficients (T : H →L[ℂ] H) (p : Sequences H × Sequences H) : ℂ :=
  ⟪p.1, coordinateDiagonal ℕ T p.2⟫_ℂ

/-- The ultraweak topology on bounded operators, given by pointwise convergence
of the coefficients of the countable diagonal representation. -/
@[instance_reducible] def ultraweakTopology (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    TopologicalSpace (H →L[ℂ] H) := TopologicalSpace.induced ultraweakCoefficients inferInstance

omit [CompleteSpace H] in
/-- The tests defining the topology are exactly the usual square-summable
series of vector coefficients. -/
theorem ultraweakTopology_eq_series :
    ultraweakTopology H = TopologicalSpace.induced
      (fun (T : H →L[ℂ] H) (p : lp (fun _ : ℕ => H) 2 × lp (fun _ : ℕ => H) 2) =>
        ∑' n, ⟪p.1 n, T (p.2 n)⟫_ℂ) inferInstance := by
  rfl

set_option maxHeartbeats 1400000 in
/-- A unital star algebra is ultraweakly dense in its bicommutant. The
finite collection of tests in a basic neighborhood is approximated jointly. -/
theorem mem_ultraweakClosure_of_mem_bicommutant (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ bicommutant S) :
    T ∈ closure[ultraweakTopology H] (S : Set (H →L[ℂ] H)) := by
  apply (closure_induced (f := ultraweakCoefficients (H := H))).mpr
  apply mem_closure_iff.mpr
  intro U hU hTU
  obtain ⟨F,u,hu,hsub⟩ := isOpen_pi_iff.mp hU (ultraweakCoefficients T) hTU
  let L := Sequences H
  let v : lp (fun _ : F => L) 2 := ⟨fun i => i.val.2, Memℓp.all _⟩
  let V : Set (lp (fun _ : F => L) 2) :=
    ⋂ i : F, (fun w : lp (fun _ : F => L) 2 => ⟪i.val.1, w i⟫_ℂ) ⁻¹' u i.val
  have hopen : IsOpen V := isOpen_iInter_of_finite fun i =>
    (hu i.val i.property).1.preimage (continuous_const.inner (lp.evalCLM ℂ (fun _ : F => L) 2 i).continuous)
  have hv : coordinateDiagonal F (coordinateDiagonal ℕ T) v ∈ V :=
    Set.mem_iInter.mpr fun i => (hu i.val i.property).2
  have approx := diagonal_mem_orbit_closure (H := L) F (S.map (diagonalHom (H := H) ℕ))
    (diagonal_mem_bicommutant ℕ S hT) v
  obtain ⟨_, hw, ⟨B,rfl⟩⟩ := mem_closure_iff.mp approx V hopen hv
  obtain ⟨A,hA,heq⟩ := B.property
  change coordinateDiagonal F B.val v ∈ V at hw
  change coordinateDiagonal ℕ A = B.val at heq
  rw [← heq] at hw
  refine ⟨ultraweakCoefficients A, hsub (fun i hi => ?_), A, hA, rfl⟩
  exact Set.mem_iInter.mp hw ⟨i,hi⟩

omit [CompleteSpace H] in
private theorem ultraweak_continuous_inner (x y : H) :
    Continuous[ultraweakTopology H, inferInstance] (fun T : H →L[ℂ] H => ⟪x, T y⟫_ℂ) := by
  let p : Sequences H × Sequences H := (lp.single 2 0 x, lp.single 2 0 y)
  let _ : TopologicalSpace (H →L[ℂ] H) := ultraweakTopology H
  have h : Continuous (fun T : H →L[ℂ] H => ultraweakCoefficients T p) :=
    (continuous_apply (A := fun _ : Sequences H × Sequences H => ℂ) p).comp
      (continuous_induced_dom (f := ultraweakCoefficients (H := H)))
  have coeff (T : H →L[ℂ] H) : ultraweakCoefficients T p = ⟪x,T y⟫_ℂ := by
    change ⟪lp.single 2 (0 : ℕ) x, coordinateDiagonal ℕ T (lp.single 2 0 y)⟫_ℂ = _
    rw [lp.inner_single_left]
    change ⟪x, T (lp.single (E := fun _ : ℕ => H) 2 0 y 0)⟫_ℂ = _
    rw [lp.single_apply_self]
  simpa only [coeff] using h

/-- Every concrete von Neumann algebra is closed for the ultraweak topology. -/
theorem ultraweak_isClosed (M : VonNeumannAlgebra H) :
    IsClosed[ultraweakTopology H] (M : Set (H →L[ℂ] H)) := by
  let _ : TopologicalSpace (H →L[ℂ] H) := ultraweakTopology H
  apply closure_subset_iff_isClosed.mp
  intro T hT
  rw [← M.centralizer_centralizer]
  intro B hB
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x, B (T y)⟫_ℂ = ⟪x,T (B y)⟫_ℂ
  rw [← adjoint_inner_left B]
  let E : Set (H →L[ℂ] H) := { A | ⟪B.adjoint x, A y⟫_ℂ = ⟪x, A (B y)⟫_ℂ }
  have hE : IsClosed[ultraweakTopology H] E :=
    isClosed_eq (ultraweak_continuous_inner _ _) (ultraweak_continuous_inner _ _)
  apply closure_minimal (t := E) _ hE hT
  intro A hA
  change ⟪B.adjoint x, A y⟫_ℂ = ⟪x, A (B y)⟫_ℂ
  rw [adjoint_inner_left]
  exact congrArg (fun X : H →L[ℂ] H => ⟪x, X y⟫_ℂ) (hB A hA).symm

/-- The relative ultraweak topology on a represented von Neumann algebra. -/
@[instance_reducible] def algebraUltraweakTopology (M : VonNeumannAlgebra H) : TopologicalSpace M.toStarSubalgebra :=
  (ultraweakTopology H).induced Subtype.val

/-- Ultraweak continuity of an intrinsic star isomorphism implies the exact
inverse-image property used to transport von Neumann generation. -/
theorem pullsBackVonNeumann_of_ultraweakContinuous {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (e : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (he : Continuous[algebraUltraweakTopology M, algebraUltraweakTopology N] e) : PullsBackVonNeumann e := by
  let _ : TopologicalSpace (H →L[ℂ] H) := ultraweakTopology H
  let _ : TopologicalSpace (K →L[ℂ] K) := ultraweakTopology K
  let _ : TopologicalSpace M.toStarSubalgebra := algebraUltraweakTopology M
  let _ : TopologicalSpace N.toStarSubalgebra := algebraUltraweakTopology N
  intro D _
  let B := D.toStarSubalgebra.comap (N.toStarSubalgebra.subtype.comp e.toStarAlgHom)
  let S := B.map M.toStarSubalgebra.subtype
  refine ⟨bicommutant S, (bicommutant_le_iff _ _).mpr (fun _ ⟨a,_,h⟩ => h ▸ a.property), ?_⟩
  have closed : IsClosed[algebraUltraweakTopology M] (B : Set M.toStarSubalgebra) :=
    (ultraweak_isClosed D).preimage
      ((continuous_induced_dom (f := fun a : N.toStarSubalgebra => a.val)).comp he)
  intro a
  constructor
  · intro ha
    have h : a ∈ closure[algebraUltraweakTopology M] (B : Set M.toStarSubalgebra) :=
      (closure_induced (f := fun a : M.toStarSubalgebra => a.val)).mpr
        (mem_ultraweakClosure_of_mem_bicommutant S ha)
    exact closure_minimal (le_refl _) closed h
  · intro ha
    exact ((bicommutant_le_iff S _).mp le_rfl) ⟨a,ha,rfl⟩

end
end InvariantProjections
