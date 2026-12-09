import InvariantProjections.BinaryCornerRepresentation

namespace InvariantProjections
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An idempotent operator with its fixed subspace as codomain. -/
def projectToFixedSpace (Q : H →L[ℂ] H) (idempotent : IsIdempotentElem Q) :
    H →L[ℂ] (Q-1).ker :=
  Q.codRestrict _ (fun x => sub_eq_zero.mpr (congrArg (fun A : H →L[ℂ] H => A x) idempotent.eq))

end InvariantProjections

namespace InvariantProjections.Tolerance
open ContinuousLinearMap MeasureTheory IspMinimal
open scoped Classical InnerProductSpace ComplexOrder
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The binary bicommutant on the fixed subspace is exactly the reference
corner of the measured algebra. Membership is tested by extending an operator
to be zero on the orthogonal complement. -/
theorem binaryCorner_mem_iff_zeroExtension (μ : Measure (ℕ → Bool))
    {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ} [CompleteSpace (Q-1).ker]
    (memQ : Q ∈ bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ)))
    (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q)
    (Y : (Q-1).ker →L[ℂ] (Q-1).ker) :
    Y ∈ bicommutant (binaryCornerRepresentation hJ μ proj weak).range ↔
      (Q-1).ker.subtypeL.comp (Y.comp (projectToFixedSpace Q proj.isIdempotentElem)) ∈
        bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ)) := by
  let K := (Q-1).ker
  let V := K.subtypeL
  let P := projectToFixedSpace Q proj.isIdempotentElem
  let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
  let π : measuredBinaryAlgebra hJ μ →⋆ₐ[ℂ] (K →L[ℂ] K) := binaryCornerRepresentation hJ μ proj weak
  let N := bicommutant π.range
  have fixed (x : K) : Q x.val = x.val := sub_eq_zero.mp x.property
  have PV (x : K) : P (V x) = x := Subtype.ext (fixed x)
  have restricted (a : measuredBinaryAlgebra hJ μ) : P.comp (a.val.comp V) = π a := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change Q ((π a x).val) = (π a x).val
    exact sub_eq_zero.mp (π a x).property
  have gen (a : measuredBinaryAlgebra hJ μ) : π a ∈ N :=
    starHom_mem_bicommutant_range (H := K) (A := measuredBinaryAlgebra hJ μ) π a
  change Y ∈ N ↔ V.comp (Y.comp P) ∈ M
  constructor
  · apply sandwich_bicommutant_mem π.range M V P
    rintro _ ⟨a,rfl⟩
    exact M.mul_mem (measuredBinary_le_ambient hJ μ a.property) memQ
  · intro lifted
    let cut : (Lp H 2 μ →L[ℂ] Lp H 2 μ) →ₗ[ℂ] (K →L[ℂ] K) := {
      toFun := fun A => P.comp (A.comp V)
      map_add' := fun a b => ContinuousLinearMap.ext fun x => P.map_add (a (V x)) (b (V x))
      map_smul' := fun z a => ContinuousLinearMap.ext fun x => P.map_smul z (a (V x)) }
    have compress (A : Lp H 2 μ →L[ℂ] Lp H 2 μ) : cut (Q * A * Q) = cut A := by
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      change Q (Q (A (Q x.val))) = Q (A x.val)
      rw [fixed x]
      exact congrArg (fun D : Lp H 2 μ →L[ℂ] Lp H 2 μ => D (A x.val)) proj.isIdempotentElem.eq
    have inN (T : Lp H 2 μ →L[ℂ] Lp H 2 μ) (hT : T ∈ M) : cut T ∈ N := by
      let F (n : ℕ) := (measuredLevel hJ μ n).range
      have hM : M = bicommutant (⨆ n, F n) :=
        (sectionRepresentation hJ).bicommutant_eq_local_levels (FieldMultiplication.representation μ)
      rw [hM] at hT
      apply sandwich_bicommutant_mem (⨆ n, F n) N P V _ hT
      intro A hA
      have mono : Monotone F := (sectionRepresentation hJ).monotone_local_levels (FieldMultiplication.representation μ)
      change A ∈ ((⨆ n, F n : StarSubalgebra ℂ _) : Set _) at hA
      rw [StarSubalgebra.coe_iSup_of_directed mono.directed_le] at hA
      have localLevel := Set.mem_iUnion.mp hA
      rcases localLevel with ⟨n,a,rfl⟩
      let Z := N.toStarSubalgebra.toSubalgebra.toSubmodule.comap cut
      have units (u v : Fin n → Bool) : Q * measuredLevel hJ μ n (B.binaryUnit n u v) * Q ∈ Z := by
        let b := measuredBinaryUnit hJ μ n u v
        change cut (Q * b.val * Q) ∈ N
        rw [compress]
        exact (congrArg (fun D : K →L[ℂ] K => D ∈ N) (restricted b)).mpr (gen b)
      have level := reference_level_compression_mem hJ μ proj weak n Z units a
      change cut (Q * measuredLevel hJ μ n a * Q) ∈ N at level
      exact (congrArg (fun D => D ∈ N) (compress (measuredLevel hJ μ n a))).mp level
    have recover : cut (V.comp (Y.comp P)) = Y := by
      apply ContinuousLinearMap.ext
      intro x
      change P (V (Y (P (V x)))) = Y x
      rw [PV,PV]
    exact (congrArg (fun A => A ∈ N) recover).mp (inN _ lifted)

end
end InvariantProjections.Tolerance
