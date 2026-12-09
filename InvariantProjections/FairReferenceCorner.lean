import InvariantProjections.FairCornerDimension
import InvariantProjections.FairPrefixTrace
import InvariantProjections.Hyperfinite
import InvariantProjections.MeasuredDecomposition
import InvariantProjections.ReferenceOrbit
import InvariantProjections.VectorTraceExtension

namespace InvariantProjections.Tolerance
open ContinuousLinearMap Filter IspMinimal MeasureTheory TailBasis
open scoped Classical InnerProductSpace Topology
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H}
  (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

omit [TopologicalSpace.SeparableSpace H] in
/-- Traciality on the infinite reference corner follows by taking the weak limit
of finite prefix compressions on the actual measured representation. -/
theorem fair_reference_compressed_trace {Q : Lp H 2 BinaryProduct.fair →L[ℂ] Lp H 2 BinaryProduct.fair}
    (weak : let o : Word (fun i => (B.site i).j) :=
        ⟨fun i => (B.site i).j, ⟨0, fun _ _ => rfl⟩⟩
      IsAuxiliaryWeakLimit hJ BinaryProduct.fair o o Q) :
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation BinaryProduct.fair))
    let Ω := Lp.const 2 BinaryProduct.fair (J 0 (1 : ℂ))
    ∀ A ∈ M, ∀ D ∈ M, ⟪Ω,A (Q (D Ω))⟫_ℂ = ⟪Ω,D (Q (A Ω))⟫_ℂ := by
  intro M Ω
  let μ := BinaryProduct.fair
  let π := sectionRepresentation hJ
  let ρ := FieldMultiplication.representation (H := H) μ
  let φ (n : ℕ) := ρ.comp (π.map n)
  let F (n : ℕ) := (φ n).range
  let S := ⨆ n, F n
  have mono : Monotone F := π.monotone_local_levels ρ
  have stage {a : Lp H 2 μ →L[ℂ] Lp H 2 μ} (ha : a ∈ S) : ∃ n, a ∈ F n := by
    change a ∈ ((⨆ n, F n : StarSubalgebra ℂ _) : Set _) at ha
    rw [StarSubalgebra.coe_iSup_of_directed mono.directed_le] at ha
    exact Set.mem_iUnion.mp ha
  rw [show M = bicommutant S from π.bicommutant_eq_local_levels ρ]
  apply compressed_trace_on_bicommutant
  intro A hA D hD
  obtain ⟨i,hi⟩ := stage hA
  obtain ⟨j,hj⟩ := stage hD
  let q (n : ℕ) := B.auxUnit n (B.auxReference n) (B.auxReference n)
  let P (n : ℕ) := φ n (q n)
  have limit (X Y : Lp H 2 μ →L[ℂ] Lp H 2 μ) :
      Tendsto (fun n => ⟪Ω,X (P n (Y Ω))⟫_ℂ) atTop (𝓝 ⟪Ω,X (Q (Y Ω))⟫_ℂ) := by
    have h : Tendsto (fun n => ⟪X.adjoint Ω,P n (Y Ω)⟫_ℂ) atTop
      (𝓝 ⟪X.adjoint Ω,Q (Y Ω)⟫_ℂ) := weak (X.adjoint Ω) (Y Ω)
    simpa only [adjoint_inner_left] using h
  apply tendsto_nhds_unique (limit A D)
  apply (limit D A).congr'
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with n hin hjn
  obtain ⟨a,ha⟩ := mono hin hi
  obtain ⟨d,hd⟩ := mono hjn hj
  change φ n a = A at ha
  change φ n d = D at hd
  have finite : ⟪Ω, φ n (d * q n * a) Ω⟫_ℂ = ⟪Ω, φ n (a * q n * d) Ω⟫_ℂ :=
    fair_prefix_compressed_trace hJ n d a
  simpa only [map_mul,ha,hd,mul_apply_eq_comp,Function.comp_apply] using finite

/-- In the fair-sign algebra the complementary matrix units have a nonzero finite
reference projection. Their total diagonal ranges and corner entries recover the
whole measured algebra. -/
theorem exists_fair_finite_corner :
    let μ := BinaryProduct.fair
    let K := Word (fun i => (B.site i).j)
    let o : K := ⟨fun i => (B.site i).j, ⟨0, fun _ _ => rfl⟩⟩
    let M := bicommutant ((sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation μ))
    ∃ U : K → K → (Lp H 2 μ →L[ℂ] Lp H 2 μ),
      (∀ i j, U i j ∈ M) ∧ (∀ i j, star (U i j) = U j i) ∧
      (∀ i j k l, U i j * U k l = if j = k then U i l else 0) ∧
      (∀ x, (∀ i, U i i x = 0) → x = 0) ∧
      (∀ T, T ∈ M ↔ ∀ i j, U o i * T * U j o ∈ M) ∧
      U o o ≠ 0 ∧ IsFiniteProjectionIn M (U o o) ∧
      ∀ n : ℕ, ∃ A : (Fin n → Bool) → (Lp H 2 μ →L[ℂ] Lp H 2 μ), LinearIndependent ℂ A ∧
        ∀ w, A w ∈ M ∧ U o o * A w = A w ∧ A w * U o o = A w := by
  intro μ K o M
  let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
  obtain ⟨_,U,mem,starU,prodU,_,weak,total⟩ := exists_measured_matrix_units hJ μ
  have fixes : U o o Ω = Ω := auxiliary_reference_fixes hJ μ (weak o o)
  have proj : IsStarProjection (U o o) := isStarProjection_iff'.mpr
    ⟨by simpa using prodU o o o o, starU o o⟩
  have cyclic : DenseRange fun A : M => (A : Lp H 2 μ →L[ℂ] Lp H 2 μ) Ω := by
    apply Dense.mono _ (reference_denseRange hJ μ)
    rintro _ ⟨a,rfl⟩
    refine ⟨⟨_, ((bicommutant_le_iff _ M).mp le_rfl) ⟨a,a.property,rfl⟩⟩,rfl⟩
  refine ⟨U,mem,starU,prodU,total,mem_iff_matrix_corner_entries M U o mem starU prodU total,?_,
    finite_projection_of_compressed_trace M Ω (U o o) (mem o o) proj fixes cyclic
      (fair_reference_compressed_trace hJ (weak o o)),fair_corner_independent hJ (mem o o) proj fixes⟩
  intro zero
  have normΩ : ‖Ω‖ = 1 := reference_section_norm J μ
  rw [zero,zero_apply] at fixes
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (((norm_zero : ‖(0 : Lp H 2 μ)‖ = 0).symm.trans
    (congrArg norm fixes)).trans normΩ)

end
end InvariantProjections.Tolerance
