import InvariantProjections.MeasuredMatrixRelations
import InvariantProjections.MatrixShift

namespace InvariantProjections.Tolerance
open MeasureTheory IspMinimal TailBasis Filter
open scoped Classical InnerProductSpace Topology
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H}
  (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

omit [TopologicalSpace.SeparableSpace H] in
/-- The reference diagonal of the complementary matrix system fixes the cyclic
reference section: each of its finite prefix projections already fixes it. -/
theorem auxiliary_reference_fixes (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    {U : Lp H 2 μ →L[ℂ] Lp H 2 μ}
    (weak : let o : Word (fun i => (B.site i).j) :=
        ⟨fun i => (B.site i).j, ⟨0, fun _ _ => rfl⟩⟩
      IsAuxiliaryWeakLimit hJ μ o o U) :
    U (Lp.const 2 μ (J 0 (1 : ℂ))) = Lp.const 2 μ (J 0 (1 : ℂ)) := by
  let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
  let q (n : ℕ) := B.auxUnit n (fun i => (B.site i.val).j) (fun i => (B.site i.val).j)
  let P (n : ℕ) := FieldMultiplication.representation μ (sectionHom hJ n (q n))
  have fixes (n : ℕ) : P n Ω = Ω := by
    apply Lp.ext
    filter_upwards [FieldMultiplication.operator_ae μ (sectionHom hJ n (q n)) Ω,
      Lp.coeFn_const 2 μ (J 0 (1 : ℂ))] with s hP hΩ
    change FieldMultiplication.operator μ (sectionHom hJ n (q n)) Ω s = Ω s
    have ref : Ω s = signedJ (J := J) s n (B.wordBasis n (fun i => B.reference s i)) :=
      hΩ.trans (reference_vector_at_level hJ s n).symm
    rw [hP, ref, sectionHom_action]
    apply congrArg (signedJ (J := J) s n)
    change B.auxUnit n _ _ (B.wordBasis n _) = _
    rw [B.auxUnit_word, ite_eq_left rfl]
  apply ext_inner_left ℂ
  intro x
  have h : Tendsto (fun n => ⟪x,P n Ω⟫_ℂ) atTop (𝓝 ⟪x,U Ω⟫_ℂ) := weak x Ω
  apply tendsto_nhds_unique h
  simpa only [fixes] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => ⟪x,Ω⟫_ℂ) atTop (𝓝 ⟪x,Ω⟫_ℂ))

/-- The actual measured Hilbert space is the countable Hilbert sum of copies
of the range of the reference complementary projection. The partial
isometries implementing the coordinate inclusions belong to the measured algebra. -/
theorem exists_measured_decomposition (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] :
    let K := Word (fun i => (B.site i).j)
    let o : K := ⟨fun i => (B.site i).j,⟨0,fun _ _ => rfl⟩⟩
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
    ∃ U : K → K → (Lp H 2 μ →L[ℂ] Lp H 2 μ),
      (∀ a b, U a b ∈ M) ∧ (∀ a b, star (U a b) = U b a) ∧
      (∀ a b c d, U a b * U c d = if b = c then U a d else 0) ∧
      (∀ T : Lp H 2 μ →L[ℂ] Lp H 2 μ, T ∈ M ↔ ∀ i j, U o i * T * U j o ∈ M) ∧
      let Q := (U o o - 1).ker
      ∃ e : Lp H 2 μ ≃ₗᵢ[ℂ] lp (fun _ : K => Q) 2,
        ∀ i (x : Q), e.symm (lp.single 2 i x) = U i o x := by
  intro K o M
  obtain ⟨_,U,mem,starU,prodU,_,_,total⟩ := exists_measured_matrix_units hJ μ
  exact ⟨U, mem, starU, prodU, mem_iff_matrix_corner_entries M U o mem starU prodU total,
    exists_matrix_unit_decomposition U o starU prodU total⟩

/-- Every probability sign model, in particular the fair model, is infinite
in the Murray–von Neumann sense. The shift acts on the complementary words. -/
theorem exists_measured_proper_isometry (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
    ∃ V ∈ M, star V * V = 1 ∧ V * star V ≠ 1 := by
  intro M
  let K := Word (fun i => (B.site i).j)
  let _ : Infinite K := B.complementary_word_infinite
  let o : K := ⟨fun i => (B.site i).j, ⟨0, fun _ _ => rfl⟩⟩
  let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
  have hΩ : ‖Ω‖ = 1 := reference_section_norm J μ
  let _ : Nontrivial (Lp H 2 μ) := ⟨⟨Ω, 0, fun h => by simp [h] at hΩ⟩⟩
  obtain ⟨_, U, mem, starU, prodU, _, _, total⟩ := exists_measured_matrix_units hJ μ
  exact exists_proper_isometry_of_matrix_units M U o mem starU prodU total

end
end InvariantProjections.Tolerance
