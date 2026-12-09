import InvariantProjections.CornerGeneration
import InvariantProjections.FairReferenceCorner
import InvariantProjections.BinaryLegInclusions
import InvariantProjections.StrongClosure

namespace InvariantProjections.Tolerance
open ContinuousLinearMap InnerProductSpace Filter IspMinimal MeasureTheory TailBasis
open scoped Classical InnerProductSpace Topology
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- The finite matrices acting on the measured Hilbert space. -/
abbrev measuredLevel (μ : Measure (ℕ → Bool)) (n : ℕ) :=
  (FieldMultiplication.representation (H := H) μ).comp (sectionHom hJ n)

/-- The constant complementary reference word, used to select the diagonal matrix unit. -/
abbrev auxiliaryReferenceWord (B : Tolerance) : Word (fun i => (B.site i).j) :=
  ⟨fun i => (B.site i).j,⟨0,fun _ _ => rfl⟩⟩

/-- The weak-limit reference projection is fixed on the left by each
finite complementary reference projection. -/
theorem referencePrefix_fixes_limit (μ : Measure (ℕ → Bool)) {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ}
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q) (n : ℕ) :
    measuredLevel hJ μ n (B.referencePrefix n) * Q = Q := by
  let P (m : ℕ) := measuredLevel hJ μ m (B.referencePrefix m)
  have nested (m : ℕ) (hn : n ≤ m) : P n * P m = P m := by
    have atLevel : sectionHom hJ m (B.inclusionTo hn (B.referencePrefix n)) =
        sectionHom hJ n (B.referencePrefix n) := by
      ext s : 1
      exact sectionHom_later hJ hn _ s
    have moved := congrArg (FieldMultiplication.representation (H := H) μ) atLevel
    change measuredLevel hJ μ m (B.inclusionTo hn (B.referencePrefix n)) = P n at moved
    rw [← moved]
    change measuredLevel hJ μ m _ * measuredLevel hJ μ m _ = measuredLevel hJ μ m _
    rw [← map_mul,B.referencePrefix_nested hn]
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x,P n (Q y)⟫_ℂ = ⟪x,Q y⟫_ℂ
  rw [← adjoint_inner_left]
  apply tendsto_nhds_unique (weak ((P n).adjoint x) y)
  apply (weak x y).congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  change ⟪x,P m y⟫_ℂ = ⟪(P n).adjoint x,P m y⟫_ℂ
  rw [adjoint_inner_left]
  exact congrArg (fun T : Lp H 2 μ →L[ℂ] Lp H 2 μ => ⟪x,T y⟫_ℂ) (nested m hm).symm

variable (B) in
/-- Replacing the two complementary words of a word matrix unit by their
reference values gives its binary matrix unit, or zero if either word differs. -/
theorem rankOne_referencePrefix (n : ℕ) (w z : Prefix B.Letters n) :
    let q := B.referencePrefix n
    let D := rankOne ℂ (B.wordBasis n w) (B.wordBasis n z)
    let E := if (fun i => (w i).2) = B.auxReference n ∧ (fun i => (z i).2) = B.auxReference n
      then B.binaryUnit n (fun i => (w i).1) (fun i => (z i).1) else 0
    q * D * q = q * E * q := by
  intro q D E
  apply ContinuousLinearMap.coe_injective
  apply (B.wordBasis n).toBasis.ext
  intro t
  change q (D (q (B.wordBasis n t))) = q (E (q (B.wordBasis n t)))
  rw [show q (B.wordBasis n t) = _ from B.referencePrefix_word n t]
  by_cases ht : (fun i => (t i).2) = B.auxReference n
  · rw [ite_eq_left ht]
    change q (⟪B.wordBasis n z,B.wordBasis n t⟫_ℂ • B.wordBasis n w) = q (E (B.wordBasis n t))
    rw [orthonormal_iff_ite.mp (B.wordBasis n).orthonormal]
    by_cases hw : (fun i => (w i).2) = B.auxReference n
    · by_cases hz : (fun i => (z i).2) = B.auxReference n
      · have he : z = t ↔ (fun i => (t i).1) = fun i => (z i).1 := by
          constructor
          · rintro rfl
            rfl
          · intro e
            exact funext fun i => Prod.ext (congrFun e i).symm ((congrFun hz i).trans (congrFun ht i).symm)
        have word : (fun i => ((w i).1,(t i).2)) = w := funext fun i =>
          Prod.ext rfl ((congrFun ht i).trans (congrFun hw i).symm)
        simp only [E,ite_eq_left (And.intro hw hz),B.binaryUnit_word,word,he]
        split <;> simp
      · have hzt : z ≠ t := fun e => hz (e ▸ ht)
        simp [E,hz,hzt]
    · simp only [E,hw,false_and,ite_false,zero_apply,map_zero,map_smul]
      rw [show q (B.wordBasis n w) = _ from B.referencePrefix_word n w,ite_eq_right hw,smul_zero]
  · simp [ht]

/-- Compressing an arbitrary finite-stage matrix gives a linear combination of
the compressed binary units at that same stage. -/
theorem reference_level_compression_mem (μ : Measure (ℕ → Bool))
    {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ} (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q)
    (n : ℕ) (S : Submodule ℂ (Lp H 2 μ →L[ℂ] Lp H 2 μ))
    (binary : ∀ u v : Fin n → Bool, Q * measuredLevel hJ μ n (B.binaryUnit n u v) * Q ∈ S)
    (a : B.Mat n) : Q * measuredLevel hJ μ n a * Q ∈ S := by
  let φ := measuredLevel hJ μ n
  let q := B.referencePrefix n
  have fixed : φ q * Q = Q := referencePrefix_fixes_limit hJ μ weak n
  have self : star (φ q) = φ q := by rw [← map_star, (B.referencePrefix_selfAdjoint n).star_eq]
  have right : Q * φ q = Q := by
    simpa only [star_mul, self, proj.isSelfAdjoint.star_eq] using congrArg star fixed
  have squeeze (x : B.Mat n) : Q * φ (q * x * q) * Q = Q * φ x * Q := by
    calc
      _ = (Q * φ q) * φ x * (φ q * Q) := by simp only [map_mul, mul_assoc]
      _ = _ := by rw [right, fixed]
  let e := B.wordBasis n
  have units (w z : Prefix B.Letters n) : Q * φ (rankOne ℂ (e w) (e z)) * Q ∈ S := by
    let cond := (fun i => (w i).2) = B.auxReference n ∧ (fun i => (z i).2) = B.auxReference n
    let E := if cond then B.binaryUnit n (fun i => (w i).1) (fun i => (z i).1) else 0
    have replace : q * rankOne ℂ (e w) (e z) * q = q * E * q := B.rankOne_referencePrefix n w z
    rw [← squeeze (rankOne ℂ (e w) (e z)), replace, squeeze]
    by_cases holds : cond
    · rw [show E = _ from ite_eq_left holds]
      exact binary (fun i => (w i).1) (fun i => (z i).1)
    · rw [show E = 0 from ite_eq_right holds, map_zero, mul_zero, zero_mul]
      exact S.zero_mem
  have decomp : a = ∑ j, rankOne ℂ (a (e j)) (e j) := by
    conv_lhs => rw [← mul_one a, one_def, ← e.sum_rankOne_eq_id]
    simp only [Finset.mul_sum, ContinuousLinearMap.mul_def, comp_rankOne]
  change Q * φ a * Q ∈ S
  rw [decomp, map_sum, Finset.mul_sum, Finset.sum_mul]
  apply S.sum_mem
  intro j _
  rw [← e.sum_repr (a (e j))]
  simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
  exact S.sum_mem fun i _ => S.smul_mem _ (units i j)

/-- A von Neumann algebra on the measured Hilbert space contains the whole reference
corner precisely when it contains the compressed binary-prefix matrix units. The corner
has unit `Q`, while the containing algebra has the ambient identity. -/
theorem reference_corner_generated_iff (μ : Measure (ℕ → Bool))
    {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ} (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q)
    (N : VonNeumannAlgebra (Lp H 2 μ)) :
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
    (∀ T ∈ M, Q * T * Q ∈ N) ↔
      ∀ n (u v : Fin n → Bool), Q * measuredLevel hJ μ n (B.binaryUnit n u v) * Q ∈ N := by
  intro M
  let π := sectionRepresentation hJ
  let ρ := FieldMultiplication.representation (H := H) μ
  let F (n : ℕ) := (measuredLevel hJ μ n).range
  have hM : M = bicommutant (⨆ n, F n) := π.bicommutant_eq_local_levels ρ
  constructor
  · intro corner n u v
    apply corner
    rw [hM]
    apply ((bicommutant_le_iff _ _).mp le_rfl)
    exact (le_iSup F n) ⟨B.binaryUnit n u v, rfl⟩
  · intro binary T mem
    rw [hM] at mem
    apply compressed_bicommutant_mem (⨆ n, F n) N Q _ mem
    intro A hA
    have mono : Monotone F := π.monotone_local_levels ρ
    change A ∈ ((⨆ n, F n : StarSubalgebra ℂ _) : Set _) at hA
    rw [StarSubalgebra.coe_iSup_of_directed mono.directed_le] at hA
    obtain ⟨n, a, rfl⟩ := Set.mem_iUnion.mp hA
    exact reference_level_compression_mem hJ μ proj weak n N.toStarSubalgebra.toSubalgebra.toSubmodule
      (binary n) a

/-- The actual complementary reference projection commutes with the action of
every binary prefix matrix unit, including units from earlier levels. -/
theorem binaryUnit_commutes_reference (μ : Measure (ℕ → Bool))
    {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ}
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q)
    (n : ℕ) (u v : Fin n → Bool) :
    Commute (measuredLevel hJ μ n (B.binaryUnit n u v)) Q := by
  let P (m : ℕ) := measuredLevel hJ μ m (B.referencePrefix m)
  apply commute_of_weak_limit (A := P) (l := atTop) weak
  filter_upwards [eventually_ge_atTop n] with m hm
  let D := B.binaryUnit n u v
  have compat : measuredLevel hJ μ m (B.inclusionTo hm D) = measuredLevel hJ μ n D := by
    apply congrArg (FieldMultiplication.representation (H := H) μ)
    ext s : 1
    exact sectionHom_later hJ hm D s
  have comm := B.inclusion_binary_aux_commute hm u v (B.auxReference m) (B.auxReference m)
  change Commute (measuredLevel hJ μ n D) (measuredLevel hJ μ m (B.referencePrefix m))
  rw [← compat]
  exact comm.map (measuredLevel hJ μ m)

/-- Every diagonal reference weak limit has the Hilbert-sum decomposition
implemented by the complementary matrix units. In this decomposition the
entries in the very same reference corner detect the full measured algebra. -/
theorem reference_corner_amplification [TopologicalSpace.SeparableSpace H]
    (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ}
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q) :
    let I := Word (fun i => (B.site i).j)
    let o := auxiliaryReferenceWord B
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
    ∃ U : I → I → (Lp H 2 μ →L[ℂ] Lp H 2 μ), U o o = Q ∧
      (∀ i j, U i j ∈ M) ∧ (∀ i j, star (U i j) = U j i) ∧
      (∀ i j k l, U i j * U k l = if j = k then U i l else 0) ∧
      (∀ T : Lp H 2 μ →L[ℂ] Lp H 2 μ, T ∈ M ↔ ∀ i j, U o i * T * U j o ∈ M) ∧
      ∃ e : Lp H 2 μ ≃ₗᵢ[ℂ] lp (fun _ : I => (Q-1).ker) 2,
        ∀ i (x : (Q-1).ker), e.symm (lp.single 2 i x) = U i o x := by
  intro I o M
  obtain ⟨_, U, mem, starU, prodU, _, limits, total⟩ := exists_measured_matrix_units hJ μ
  have same : U o o = Q := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    exact tendsto_nhds_unique (limits o o x y) (weak x y)
  refine ⟨U, same, mem, starU, prodU, mem_iff_matrix_corner_entries M U o mem starU prodU total, ?_⟩
  rw [← same]
  exact exists_matrix_unit_decomposition U o starU prodU total

/-- The full measured algebra consists exactly of the bounded operators whose
entries, moved to the reference range, belong to the algebra generated by
the compressed binary matrix units. -/
theorem measured_algebra_iff_binary_entries [TopologicalSpace.SeparableSpace H]
    (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ}
    (memQ : Q ∈ bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ)))
    (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q) :
    let I := Word (fun i => (B.site i).j)
    let o := auxiliaryReferenceWord B
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
    let D : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ) := {X | ∃ (n : ℕ) (u v : Fin n → Bool),
      Q * measuredLevel hJ μ n (B.binaryUnit n u v) * Q = X}
    let N := bicommutant (StarAlgebra.adjoin ℂ D)
    ∃ (U : I → I → (Lp H 2 μ →L[ℂ] Lp H 2 μ)) (e : Lp H 2 μ ≃ₗᵢ[ℂ] lp (fun _ : I => (Q-1).ker) 2),
      U o o = Q ∧ (∀ i j, U i j ∈ M) ∧ (∀ i j, star (U i j) = U j i) ∧
      (∀ i j k l, U i j * U k l = if j = k then U i l else 0) ∧
      (∀ i (x : (Q-1).ker), e.symm (lp.single 2 i x) = U i o x) ∧
      ∀ T : Lp H 2 μ →L[ℂ] Lp H 2 μ, T ∈ M ↔ ∀ i j, U o i * T * U j o ∈ N := by
  intro I o M D N
  have gen := reference_corner_generated_iff hJ μ proj weak
  have unitsM := (gen M).mp (fun T hT => M.mul_mem (M.mul_mem memQ hT) memQ)
  have incl : N ≤ M := by
    apply (bicommutant_le_iff _ M).mpr
    apply StarAlgebra.adjoin_le
    rintro _ ⟨n,u,v,rfl⟩
    exact unitsM n u v
  have corner := (gen N).mpr (fun n u v =>
    ((bicommutant_le_iff _ N).mp le_rfl) (StarAlgebra.subset_adjoin ℂ D ⟨n,u,v,rfl⟩))
  obtain ⟨U, same, mem, starU, prodU, entries, e, col⟩ := reference_corner_amplification hJ μ weak
  refine ⟨U, e, same, mem, starU, prodU, col, fun T => ⟨?_, ?_⟩⟩
  · intro hT i j
    have left : Q * U o i = U o i := by
      rw [← same]
      simpa using prodU o o o i
    have right : U j o * Q = U j o := by
      rw [← same]
      simpa using prodU j o o o
    have support : Q * (U o i * T * U j o) * Q = U o i * T * U j o := calc
      _ = (Q * U o i) * T * (U j o * Q) := by simp only [mul_assoc]
      _ = _ := by rw [left,right]
    exact support ▸ corner _ ((entries T).mp hT i j)
  · exact fun allEntries => (entries T).mpr (fun i j => incl (allEntries i j))

/-- The compressed binary matrix units form the usual unital dyadic matrix
system with identity `Q` on the corner. -/
theorem reference_corner_dyadic_units (μ : Measure (ℕ → Bool))
    {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ} (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q) :
    let E (n : ℕ) (u v : Fin n → Bool) := Q * measuredLevel hJ μ n (B.binaryUnit n u v) * Q
    (∀ n u v, star (E n u v) = E n v u) ∧
    (∀ n u v w z, E n u v * E n w z = if v = w then E n u z else 0) ∧
    (∀ n, ∑ u : Fin n → Bool, E n u u = Q) ∧
    ∀ n u v, E n u v = E (n+1) (Fin.snoc u false) (Fin.snoc v false) +
      E (n+1) (Fin.snoc u true) (Fin.snoc v true) := by
  intro E
  let X (n : ℕ) (u v : Fin n → Bool) := measuredLevel hJ μ n (B.binaryUnit n u v)
  have comm (n : ℕ) (u v : Fin n → Bool) : Commute (X n u v) Q :=
    binaryUnit_commutes_reference hJ μ weak n u v
  have cut (n : ℕ) (u v : Fin n → Bool) : E n u v = X n u v * Q := by
    change Q * X n u v * Q = _
    rw [← (comm n u v).eq,mul_assoc,proj.isIdempotentElem.eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n u v
    dsimp only [E]
    simp only [star_mul, proj.isSelfAdjoint.star_eq, ← map_star, B.star_binaryUnit, mul_assoc]
  · intro n u v w z
    have middle : Q * (X n w z * Q) = X n w z * Q := by
      rw [← mul_assoc, ← (comm n w z).eq, mul_assoc, proj.isIdempotentElem.eq]
    rw [cut n u v, cut n w z]
    calc
      _ = X n u v * X n w z * Q := by
        rw [mul_assoc (X n u v) Q (X n w z * Q), middle,
          mul_assoc (X n u v) (X n w z) Q]
      _ = _ := by
        dsimp only [X]
        rw [← map_mul, B.binaryUnit_mul]
        split <;> simp only [cut, X, map_zero, zero_mul]
  · intro n
    simp_rw [cut]
    rw [← Finset.sum_mul]
    change (∑ u : Fin n → Bool, measuredLevel hJ μ n (B.binaryUnit n u u)) * Q = Q
    rw [← map_sum, B.sum_binaryUnit_diag, map_one, one_mul]
  · intro n u v
    have compat := congrArg (FieldMultiplication.representation (H := H) μ)
      ((sectionRepresentation hJ).compatible n (B.binaryUnit n u v))
    change measuredLevel hJ μ (n+1) (B.inclusion n (B.binaryUnit n u v)) = X n u v at compat
    rw [B.inclusion_binaryUnit, map_add] at compat
    simp only [cut]
    rw [← compat,add_mul]

/-- The compressed binary prefix matrices have the original cylinder vector state.
For the fair law this is the normalized matrix trace at every level. -/
theorem reference_corner_binary_state [TopologicalSpace.SeparableSpace H]
    (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ} (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q)
    (n : ℕ) (u v : Fin n → Bool) :
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    ⟪Ω, (Q * measuredLevel hJ μ n (B.binaryUnit n u v) * Q) Ω⟫_ℂ =
      if u = v then (μ.real (BinaryProduct.readPrefix n ⁻¹' {v}) : ℂ) else 0 := by
  intro Ω
  have fixes : Q Ω = Ω := auxiliary_reference_fixes hJ μ weak
  have prefixFix : measuredLevel hJ μ n (B.referencePrefix n) Ω = Ω := by
    have h := congrArg (fun X : Lp H 2 μ →L[ℂ] Lp H 2 μ => X Ω)
      (referencePrefix_fixes_limit hJ μ weak n)
    simpa only [mul_apply_eq_comp, Function.comp_apply, fixes] using h
  have adj : Q.adjoint = Q := proj.isSelfAdjoint.star_eq
  let X := measuredLevel hJ μ n (B.binaryUnit n u v)
  change ⟪Ω,Q (X (Q Ω))⟫_ℂ = _
  rw [← adjoint_inner_left, adj, fixes]
  have state := measured_leg_state hJ μ n u v (B.auxReference n) (B.auxReference n)
  change ⟪Ω,measuredLevel hJ μ n (B.binaryUnit n u v * B.referencePrefix n) Ω⟫_ℂ = _ at state
  simpa only [map_mul, mul_apply_eq_comp, Function.comp_apply, prefixFix, true_and,
    eq_self] using state

/-- On each finite binary stage, the vectors obtained from the reference
section are orthogonal across distinct matrix units. Each squared norm
is the probability of the column word, including for correlated sign laws. -/
theorem reference_corner_binary_inner [TopologicalSpace.SeparableSpace H]
    (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ} (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q)
    (n : ℕ) (u v w z : Fin n → Bool) :
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    let E (i j : Fin n → Bool) := Q * measuredLevel hJ μ n (B.binaryUnit n i j) * Q
    ⟪E u v Ω, E w z Ω⟫_ℂ = if u = w ∧ v = z
      then (μ.real (BinaryProduct.readPrefix n ⁻¹' {z}) : ℂ) else 0 := by
  intro Ω E
  obtain ⟨adj, prod, _, _⟩ := reference_corner_dyadic_units hJ μ proj weak
  have swap : (E u v).adjoint = E v u := adj n u v
  have mult : E v u * E w z = if u = w then E v z else 0 := prod n v u w z
  rw [← adjoint_inner_right, swap]
  change ⟪Ω, (E v u * E w z) Ω⟫_ℂ = _
  rw [mult]
  by_cases same : u = w
  · simpa only [same, ite_true, true_and] using reference_corner_binary_state hJ μ proj weak n v z
  · simp [same]

/-- The closed span of the finite binary matrix-unit orbit of the reference
section is exactly the range of the reference projection. This holds for every
probability law on signs. -/
theorem reference_corner_binary_total [TopologicalSpace.SeparableSpace H]
    (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    {Q : Lp H 2 μ →L[ℂ] Lp H 2 μ} (proj : IsStarProjection Q)
    (weak : IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q) :
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    let V : Set (Lp H 2 μ) := {x | ∃ (n : ℕ) (u v : Fin n → Bool),
      (Q * measuredLevel hJ μ n (B.binaryUnit n u v) * Q) Ω = x}
    (Submodule.span ℂ V).topologicalClosure = (Q - 1).ker := by
  intro Ω V
  let D := Submodule.span ℂ V
  have fix : Q Ω = Ω := auxiliary_reference_fixes hJ μ weak
  have idem (x : Lp H 2 μ) : Q (Q x) = Q x :=
    congrArg (fun T : Lp H 2 μ →L[ℂ] Lp H 2 μ => T x) proj.isIdempotentElem.eq
  have support : D ≤ (Q - 1).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,u,v,rfl⟩
    exact sub_eq_zero.mpr (idem _)
  refine le_antisymm (D.topologicalClosure_minimal support (Q-1).isClosed_ker) ?_
  let ev : (Lp H 2 μ →L[ℂ] Lp H 2 μ) →ₗ[ℂ] Lp H 2 μ :=
    { toFun := fun A => A Ω
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := D.topologicalClosure.comap Q.toLinearMap
  have closed : IsClosed (L : Set (Lp H 2 μ)) := D.isClosed_topologicalClosure.preimage Q.continuous
  let O : Set (Lp H 2 μ) := {x | ∃ (n : ℕ) (a : B.Mat n), measuredLevel hJ μ n a Ω = x}
  have includes : Submodule.span ℂ O ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,a,rfl⟩
    have h := reference_level_compression_mem hJ μ proj weak n (D.comap ev)
      (fun u v => Submodule.subset_span (show _ ∈ V from ⟨n,u,v,rfl⟩)) a
    change Q (measuredLevel hJ μ n a (Q Ω)) ∈ D at h
    rw [fix] at h
    exact D.le_topologicalClosure h
  have total : ⊤ ≤ L := calc
    ⊤ = (Submodule.span ℂ O).topologicalClosure := (reference_cyclic hJ μ).symm
    _ ≤ L := (Submodule.span ℂ O).topologicalClosure_minimal includes closed
  intro x hx
  have hit : Q x ∈ D.topologicalClosure := total (Submodule.mem_top (R := ℂ) (x := x))
  have fixed : Q x = x := sub_eq_zero.mp hx
  rwa [fixed] at hit

/-- In the fair representation the reference section separates the finite corner.
Consequently the trace supplied by this vector is faithful on the corner. -/
theorem fair_reference_corner_separates {Q : Lp H 2 BinaryProduct.fair →L[ℂ] Lp H 2 BinaryProduct.fair}
    (weak : IsAuxiliaryWeakLimit hJ BinaryProduct.fair (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q) :
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation BinaryProduct.fair))
    let Ω := Lp.const 2 BinaryProduct.fair (J 0 (1 : ℂ))
    ∀ A ∈ M, A * Q = A → A Ω = 0 → A = 0 := by
  intro M Ω A hA right vanishes
  have cyclic : DenseRange fun a : M => (a : Lp H 2 BinaryProduct.fair →L[ℂ] Lp H 2 BinaryProduct.fair) Ω := by
    apply Dense.mono _ (reference_denseRange hJ BinaryProduct.fair)
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨_, ((bicommutant_le_iff _ M).mp le_rfl) ⟨a, a.property, rfl⟩⟩, rfl⟩
  exact corner_separating_of_compressed_trace M Ω Q cyclic
    (fair_reference_compressed_trace hJ weak) hA right vanishes
/-- In the fair measured model the reference is a finite corner with the
compressed binary matrix units as generators, their normalized trace, and a
separating reference vector. The reference range is the cyclic subspace. -/
theorem exists_fair_binary_reference_corner [TopologicalSpace.SeparableSpace H] :
    let μ := BinaryProduct.fair
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map (FieldMultiplication.representation μ))
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    ∃ Q : Lp H 2 μ →L[ℂ] Lp H 2 μ, Q Ω = Ω ∧ IsFiniteProjectionIn M Q ∧
      IsAuxiliaryWeakLimit hJ μ (auxiliaryReferenceWord B) (auxiliaryReferenceWord B) Q ∧
      (∀ A ∈ M, ∀ D ∈ M, ⟪Ω,A (Q (D Ω))⟫_ℂ = ⟪Ω,D (Q (A Ω))⟫_ℂ) ∧
      (∀ N : VonNeumannAlgebra (Lp H 2 μ),
        (∀ T ∈ M, Q * T * Q ∈ N) ↔
          ∀ n (u v : Fin n → Bool), Q * measuredLevel hJ μ n (B.binaryUnit n u v) * Q ∈ N) ∧
      (∀ n (u v : Fin n → Bool), ⟪Ω,(Q * measuredLevel hJ μ n (B.binaryUnit n u v) * Q) Ω⟫_ℂ =
        if u = v then (((2⁻¹ : ENNReal)^n).toReal : ℂ) else 0) ∧
      (∀ A ∈ M, A * Q = A → A Ω = 0 → A = 0) ∧
      (Submodule.span ℂ {x | ∃ (n : ℕ) (u v : Fin n → Bool),
        (Q * measuredLevel hJ μ n (B.binaryUnit n u v) * Q) Ω = x}).topologicalClosure = (Q - 1).ker := by
  intro μ M Ω
  let o := auxiliaryReferenceWord B
  obtain ⟨_, U, mem, starU, prodU, _, weakU, _⟩ := exists_measured_matrix_units hJ μ
  let Q := U o o
  have weak : IsAuxiliaryWeakLimit hJ μ o o Q := weakU o o
  have proj : IsStarProjection Q := isStarProjection_iff'.mpr
    ⟨by simpa using prodU o o o o, starU o o⟩
  have fix : Q Ω = Ω := auxiliary_reference_fixes hJ μ weak
  have cyclic : DenseRange fun a : M => (a : Lp H 2 μ →L[ℂ] Lp H 2 μ) Ω := by
    apply Dense.mono _ (reference_denseRange hJ μ)
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨_, ((bicommutant_le_iff _ M).mp le_rfl) ⟨a,a.property,rfl⟩⟩,rfl⟩
  refine ⟨Q, fix, finite_projection_of_compressed_trace M Ω Q (mem o o) proj fix cyclic
    (fair_reference_compressed_trace hJ weak), weak, fair_reference_compressed_trace hJ weak,
    reference_corner_generated_iff hJ μ proj weak, ?_,
    fair_reference_corner_separates hJ weak, reference_corner_binary_total hJ μ proj weak⟩
  · intro n u v
    have state := reference_corner_binary_state hJ μ proj weak n u v
    simpa only [μ, Ω, Measure.real, BinaryProduct.fair_prefix_mass] using state
end
end InvariantProjections.Tolerance
