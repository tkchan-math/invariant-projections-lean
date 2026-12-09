import InvariantProjections.BinaryCornerRealization
import InvariantProjections.SpatialMatrixUnits
import Mathlib.Basic.Denumerable

namespace InvariantProjections.Tolerance
open ContinuousLinearMap IspMinimal MeasureTheory TailBasis
open scoped Classical
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H}
  (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The measured algebra on the whole direct integral is unitarily conjugate
to the countable spatial amplification of the binary algebra on the reference
range. The corner agrees with the reference projection specified by its weak limit. -/
theorem measured_spatial_amplification (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ]
    {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ} [CompleteSpace (Q-1).ker]
    (memQ : Q ∈ bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ)))
    (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q) :
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
    let N := bicommutant (binaryCornerRepresentation hJ μ proj weak).range
    ∃ e : Lp H 2 μ ≃ₗᵢ[ℂ] lp (fun _ : ℕ => (Q-1).ker) 2,
      M = pullVonNeumann e.conjStarAlgEquiv (spatialAmplification ℕ N) := by
  intro M N
  let I := Word (fun i => (B.site i).j)
  let _ : Infinite I := B.complementary_word_infinite
  let index : ℕ ≃ I := (Classical.choice (inferInstance : Nonempty (I ≃ ℕ))).symm
  let ref := auxiliaryReferenceWord B
  let o := index.symm ref
  obtain ⟨_, U, mem, starU, prodU, _, limits, total⟩ := exists_measured_matrix_units hJ μ
  let V (i j : ℕ) := U (index i) (index j)
  have same : V o o = Q := by
    change U (index (index.symm ref)) (index (index.symm ref)) = Q
    rw [index.apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    exact fun x => tendsto_nhds_unique (limits ref ref x y) (weak x y)
  have prodV (i j k l : ℕ) : V i j * V k l = if j = k then V i l else 0 := by
    simpa only [V, Equiv.apply_eq_iff_eq] using prodU (index i) (index j) (index k) (index l)
  have totalV (x : Lp H 2 μ) (hx : ∀ i, V i i x = 0) : x = 0 := by
    apply total
    intro i
    simpa only [V, index.apply_symm_apply] using hx (index.symm i)
  obtain ⟨e, _, full⟩ := spatialAmplification_of_matrix_units M V o Q same
    (fun i j => mem (index i) (index j)) (fun i j => starU (index i) (index j))
    (fun i j k l => by
      by_cases h : j = k
      · simpa only [ite_eq_left h] using prodV i j k l
      · simpa only [ite_eq_right h] using prodV i j k l)
    totalV N (projectToFixedSpace Q proj.isIdempotentElem) (fun _ => rfl)
    (binaryCorner_mem_iff_zeroExtension hJ μ memQ proj weak)
  exact ⟨e,full⟩

end
end InvariantProjections.Tolerance
