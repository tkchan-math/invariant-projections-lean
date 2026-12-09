import InvariantProjections.BinaryCornerRealization
import InvariantProjections.FairSpatialGNS
import InvariantProjections.FactorCenter
import InvariantProjections.MatrixCornerCenter
import InvariantProjections.CornerDimension
import InvariantProjections.CARMatrices
import InvariantProjections.VectorTraceExtension
import InvariantProjections.MeasuredDecomposition
import InvariantProjections.MeasuredAuxiliaryOperators
import InvariantProjections.AuxiliaryMeasuredAction
import InvariantProjections.MeasuredWeakLimit
import InvariantProjections.AuxiliaryWeakLimit
import InvariantProjections.WeakBasisLimit
import InvariantProjections.AuxiliaryFiberAction
import InvariantProjections.AuxiliaryMatrixUnits
import InvariantProjections.StrongClosure
import InvariantProjections.TailLegLimit
import InvariantProjections.FiniteTensorModel
import InvariantProjections.FlipSupport
import InvariantProjections.Hyperfinite
import InvariantProjections.LegState
import InvariantProjections.RepresentedLegs
import InvariantProjections.IsomorphismTransport
import InvariantProjections.IntrinsicTransport
import InvariantProjections.UltraweakTransport
import InvariantProjections.CylinderDiagonal
import InvariantProjections.SpatialTransport
import InvariantProjections.MeasuredGNS
import InvariantProjections.DyadicSizes
import InvariantProjections.CyclicGNS
import InvariantProjections.ReferenceOrbit
import InvariantProjections.NonsingularCommutant
import InvariantProjections.BinaryResampling
import InvariantProjections.FairCommutant
import InvariantProjections.FlipIntertwiner
import InvariantProjections.FairFlips
import InvariantProjections.InvariantCut
import InvariantProjections.ReferenceState
import InvariantProjections.SignedIntegral
import InvariantProjections.SignedFactorSite
import InvariantProjections.BinaryCoordinates
import InvariantProjections.BinaryErgodicity
import InvariantProjections.BinaryProduct
import InvariantProjections.MeasuredFamily
import InvariantProjections.SaturatedMeasure
import InvariantProjections.Bicommutant
import InvariantProjections.FieldMultiplication
import InvariantProjections.ContinuousFamily
import InvariantProjections.SignedRepresentation
import InvariantProjections.CompatibleOperators
import InvariantProjections.GenerationBudget
import InvariantProjections.RepresentedLimit
import InvariantProjections.Amplification
import InvariantProjections.StarExpressions
import InvariantProjections.FiniteGenerator
import InvariantProjections.SignedLimit
import InvariantProjections.DyadicStep
import InvariantProjections.DyadicPadding
import InvariantProjections.SignedReach
import InvariantProjections.FastTower
import InvariantProjections.Transfer
import Minimal.Main
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.SeparableMeasure

namespace InvariantProjections

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The one-sided projection equation is equivalent to invariance of its range. -/
theorem invariant_iff_range {p T : H →L[ℂ] H} (hp : IsStarProjection p) :
    (1 - p) * T * p = 0 ↔ p.range ∈ Module.End.invtSubmodule T := by
  rw [invariant_iff_mul_eq, ContinuousLinearMap.IsIdempotentElem.range_mem_invtSubmodule_iff hp.isIdempotentElem]
  exact eq_comm

/-- A Hilbert-space realization with trivial closed invariant-subspace lattice
has precisely the two scalar invariant projections. -/
theorem projection_trivial_of_closed_subspaces {T p : H →L[ℂ] H}
    (transitive : ∀ M : Submodule ℂ H, IsClosed (M : Set H) →
      (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤)
    (hp : IsStarProjection p) (hinv : (1 - p) * T * p = 0) : p = 0 ∨ p = 1 := by
  have h := (invariant_iff_range hp).mp hinv
  rcases transitive p.range (ContinuousLinearMap.IsIdempotentElem.isClosed_range hp.isIdempotentElem)
    (fun x hx => (Module.End.mem_invtSubmodule _).mp h hx) with hbot | htop
  · left
    ext x
    have hmem : p x ∈ p.range := ⟨x,rfl⟩
    simpa [hbot] using hmem
  · right
    ext x
    obtain ⟨y,hy⟩ := LinearMap.range_eq_top.mp htop x
    change p x = x
    rw [← hy]
    exact congrArg (fun f : H →L[ℂ] H => f y) hp.isIdempotentElem.eq

/-- Gelfand's formula in the real-valued convention used by the release statement. -/
theorem power_roots_tendsto_zero {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a : A} (ha : spectralRadius ℂ a = 0) :
    Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
  have h := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
  rw [ha] at h
  simpa only [Function.comp_def, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- The operator in the indicated algebra satisfies the three conclusions
of the manuscript, including the one-sided invariant-projection equation. -/
def IsCounterexampleIn (M : VonNeumannAlgebra H) (T : H →L[ℂ] H) : Prop :=
  T ∈ M ∧ T ≠ 0 ∧ ‖T‖ ≤ 1 ∧
    Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
    (∀ N : VonNeumannAlgebra H, T ∈ N → ∀ b ∈ M, b ∈ N) ∧
    ∀ p ∈ M, IsStarProjection p → (1 - p) * T * p = 0 → p = 0 ∨ p = 1

/-- Operator-level existence in a specified concrete von Neumann algebra. -/
def CounterexampleIn (M : VonNeumannAlgebra H) : Prop := ∃ T, IsCounterexampleIn M T

/-- A relative counterexample rules out nontrivial central projections in its algebra. -/
theorem trivial_central_projections_of_counterexample {M : VonNeumannAlgebra H} (witness : CounterexampleIn M)
    {p : H →L[ℂ] H} (hp : p ∈ M) (proj : IsStarProjection p)
    (central : ∀ A ∈ M, Commute p A) : p = 0 ∨ p = 1 := by
  obtain ⟨T,mem,_,_,_,_,lattice⟩ := witness
  exact lattice p hp proj (invariant_of_commute proj.isIdempotentElem.eq (central T mem))

/-- Triviality of the relative invariant-projection lattice forces the ambient
von Neumann algebra to have scalar center. -/
theorem hasScalarCenter_of_counterexample {M : VonNeumannAlgebra H} (witness : CounterexampleIn M) :
    HasScalarCenter M := by
  rcases subsingleton_or_nontrivial H with h | h
  · let _ : Subsingleton H := h
    intro A _ _
    exact ⟨0, ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩
  · let _ : Nontrivial H := h
    exact hasScalarCenter_of_trivial_projections M fun _ hp proj central =>
      trivial_central_projections_of_counterexample witness hp proj central

/-- Unitary conjugation transports the specified generator, its power norms
and its entire relative invariant-projection lattice. -/
theorem isCounterexampleIn_of_spatial_equivalence {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : H ≃ₗᵢ[ℂ] K)
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (hm : ∀ a : H →L[ℂ] H, a ∈ M ↔ U.conjStarAlgEquiv a ∈ N)
    {T : H →L[ℂ] H} (h : IsCounterexampleIn M T) : IsCounterexampleIn N (U.conjStarAlgEquiv T) := by
  let e := U.conjStarAlgEquiv
  change IsCounterexampleIn N (e T)
  obtain ⟨hT,hn,hc,hq,hg,hi⟩ := h
  refine ⟨(hm T).mp hT,fun hz => hn (e.injective (hz.trans (map_zero e).symm)),?_,?_,?_,?_⟩
  · exact (StarAlgEquiv.norm_map e T).le.trans hc
  · have hpow (n : ℕ) : ‖e T ^ n‖ = ‖T ^ n‖ :=
      (congrArg norm (map_pow e T n).symm).trans (StarAlgEquiv.norm_map e (T ^ n))
    simpa only [hpow] using hq
  · intro P hp b hb
    have hP : T ∈ pullVonNeumann e P := hp
    have hm' : e.symm b ∈ M := (hm _).mpr (by change e (e.symm b) ∈ N; simpa using hb)
    have he := hg (pullVonNeumann e P) hP _ hm'
    change e (e.symm b) ∈ P at he
    simpa using he
  · intro p hp hproj hinv
    have hpM : e.symm p ∈ M := (hm _).mpr (by change e (e.symm p) ∈ N; simpa using hp)
    have eq : (1-e.symm p)*T*e.symm p = 0 := by
      simpa only [map_mul,map_sub,map_one,map_zero,StarAlgEquiv.symm_apply_apply] using congrArg e.symm hinv
    obtain hz | ho := hi _ hpM (hproj.map e.symm) eq
    · exact Or.inl (by simpa using congrArg e hz)
    · exact Or.inr (by simpa using congrArg e ho)

/-- Existence of an operator witness transports to every spatially equivalent
representation of the ambient algebra. -/
theorem counterexampleIn_of_spatial_equivalence {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : H ≃ₗᵢ[ℂ] K)
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (hm : ∀ a : H →L[ℂ] H, a ∈ M ↔ U.conjStarAlgEquiv a ∈ N)
    (h : CounterexampleIn M) : CounterexampleIn N := by
  obtain ⟨T,hT⟩ := h
  exact ⟨U.conjStarAlgEquiv T, isCounterexampleIn_of_spatial_equivalence U M N hm hT⟩

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1000000 in
/-- The prescribed-factor step, assuming a star isomorphism which pulls back
von Neumann subalgebras. It applies even when the two given representations
have different Hilbert space multiplicities. -/
theorem isCounterexampleIn_of_factor_isomorphism {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (e : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (pull : PullsBackVonNeumann e)
    (a : M.toStarSubalgebra) (ha : IsCounterexampleIn M a.val) : IsCounterexampleIn N (e a).val := by
  let _ : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
    rw [VonNeumannAlgebra.coe_toStarSubalgebra, ← M.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  let _ : IsClosed (N.toStarSubalgebra : Set (K →L[ℂ] K)) := by
    rw [VonNeumannAlgebra.coe_toStarSubalgebra, ← N.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  obtain ⟨_,ne,bound,roots,gen,lat⟩ := ha
  refine ⟨(e a).property,?_,(StarAlgEquiv.norm_map e a).le.trans bound,?_,
    generates_of_subalgebra_pullback e pull a gen,?_⟩
  · intro hz
    have h : e a = 0 := Subtype.ext hz
    exact ne (congrArg (fun b : M.toStarSubalgebra => b.val) ((map_eq_zero_iff e e.injective).mp h))
  · have power (n : ℕ) : ‖(e a).val ^ n‖ = ‖a.val ^ n‖ := generator_power_norm_equiv e a n
    simpa only [power] using roots
  · intro p hp proj inv
    let q : N.toStarSubalgebra := ⟨p,hp⟩
    have hq : IsStarProjection q := isStarProjection_iff'.mpr
      ⟨Subtype.ext proj.isIdempotentElem.eq, Subtype.ext proj.isSelfAdjoint.star_eq⟩
    have trivial (b : M.toStarSubalgebra) (hb : IsStarProjection b) (hi : (1-b)*a*b = 0) : b = 0 ∨ b = 1 := by
      have h := lat b.val b.property (hb.map M.toStarSubalgebra.subtype)
        (congrArg (fun c : M.toStarSubalgebra => c.val) hi)
      exact h.imp Subtype.ext Subtype.ext
    have h := trivial_invariant_projections_of_equiv e a trivial q hq (Subtype.ext inv)
    exact h.imp (congrArg Subtype.val) (congrArg Subtype.val)

/-- An ultraweakly continuous intrinsic isomorphism carries the specified
operator, including its generating property and one-sided lattice, to the target. -/
theorem isCounterexampleIn_of_normal_isomorphism {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (e : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (he : Continuous[algebraUltraweakTopology M, algebraUltraweakTopology N] e)
    (a : M.toStarSubalgebra) (ha : IsCounterexampleIn M a.val) : IsCounterexampleIn N (e a).val :=
  isCounterexampleIn_of_factor_isomorphism e (pullsBackVonNeumann_of_ultraweakContinuous e he) a ha

/-- The operator-level conclusion follows for each member of the measured
family whose central projections are trivial. Identifying a factor of the
prescribed type still requires a separate representation theorem. -/
theorem counterexampleIn_of_central_lattice (M : VonNeumannAlgebra H) (T : H →L[ℂ] H)
    (hT : T ∈ M) (hne : T ≠ 0) (hc : ‖T‖ ≤ 1) (hq : spectralRadius ℂ T = 0)
    (hgen : ∀ N : VonNeumannAlgebra H, T ∈ N → M ≤ N)
    (hlat : ∀ p ∈ M, IsStarProjection p → (1-p)*T*p = 0 → ∀ b ∈ M, Commute p b)
    (hfactor : ∀ p ∈ M, IsStarProjection p → (∀ b ∈ M, Commute p b) → p = 0 ∨ p = 1) :
    CounterexampleIn M :=
  ⟨T,hT,hne,hc,power_roots_tendsto_zero hq,
    fun N hN _ hb => hgen N hN hb,
    fun p hp hproj he => hfactor p hp hproj (hlat p hp hproj he)⟩

set_option maxHeartbeats 1500000 in
/-- The specific measured algebra for fair binary signs has a nonzero
quasinilpotent generator with no nontrivial relative invariant projection. -/
theorem counterexampleIn_fair_measured_algebra :
    let B := fastBudget generationBudget
    ∀ (J : ∀ n, (B.level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2)
      (hJ : IspMinimal.IsEmbed (B.signedTower (fun _ => false)).V J),
      CounterexampleIn (bicommutant ((Tolerance.sectionRepresentation hJ).localClosure.map
        (FieldMultiplication.representation BinaryProduct.fair))) := by
  intro B J hJ
  let π := Tolerance.sectionRepresentation hJ
  obtain ⟨a,hiso,hl,hc,hq,hgen,ht⟩ := common_field_on hJ
  let μ := BinaryProduct.fair
  let T := FieldMultiplication.representation μ a
  let M := bicommutant (π.localClosure.map (FieldMultiplication.representation μ))
  obtain ⟨hm,hc',hq',hg,hi⟩ := FieldMultiplication.measured_generator μ a _ hgen hc hq ht
  let e : IspMinimal.ℓ2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  have he : e ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : IspMinimal.ℓ2 => v 0) h
    change (lp.single 2 (0 : ℕ) (1 : ℂ) : IspMinimal.ℓ2) 0 = 0 at h0
    rw [lp.single_apply_self] at h0
    exact one_ne_zero h0
  have hT : T ≠ 0 := FieldMultiplication.representation_ne_zero μ
    (fun s => transitive_ne_zero_on_l2 (a s) (ht s))
  refine ⟨T,hm,hT,hc',power_roots_tendsto_zero hq',fun N hN _ hb => hg N hN hb,?_⟩
  intro p hp hp' hinv
  obtain ⟨hs,eq⟩ := FieldMultiplication.invariant_is_cut μ π.localClosure a ht hp hp' hinv e he
  rw [eq] at hp ⊢
  exact Tolerance.fair_cut_trivial hJ e he hs hp

open MeasureTheory in
set_option maxHeartbeats 1500000 in
/-- A single field works for every ergodic quasi-invariant probability on signs.
Triviality of invariant projections follows from the measure hypotheses alone. -/
theorem common_witness_with_source_bounds
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IspMinimal.IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J) :
    let π := Tolerance.sectionRepresentation hJ
    ∃ a, ‖a‖ ≤ 1 ∧ spectralRadius ℂ a = 0 ∧ π.Generates a ∧ ∀ (μ : Measure TailFlips.Signs) [IsProbabilityMeasure μ],
      (∀ t, Measure.QuasiMeasurePreserving (TailFlips.flip t) μ μ) →
      (∀ C : Set TailFlips.Signs, MeasurableSet C →
        (∀ t, (TailFlips.flip t) ⁻¹' C =ᵐ[μ] C) → μ C = 0 ∨ μ Cᶜ = 0) →
      let T := FieldMultiplication.representation μ a
      let M := bicommutant (π.localClosure.map (FieldMultiplication.representation μ))
      T ∈ M ∧ T ≠ 0 ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
        (∀ N : VonNeumannAlgebra (Lp IspMinimal.ℓ2 2 μ), T ∈ N → M ≤ N) ∧
        ∀ P ∈ M, IsStarProjection P → (1-P)*T*P = 0 → P = 0 ∨ P = 1 := by
  intro π
  obtain ⟨a,_,_,hc,hq,hgen,ht⟩ := common_field_on hJ
  refine ⟨a,hc,hq,hgen,?_⟩
  intro μ _ hn hz
  obtain ⟨hm,hc',hq',hg,_⟩ := FieldMultiplication.measured_generator μ a _ hgen hc hq ht
  refine ⟨hm,FieldMultiplication.representation_ne_zero μ
    (fun s => transitive_ne_zero_on_l2 (a s) (ht s)),hc',hq',hg,?_⟩
  intro P hP hproj heq
  let e : IspMinimal.ℓ2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  have he : e ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : IspMinimal.ℓ2 => v 0) h
    change (lp.single 2 (0 : ℕ) (1 : ℂ) : IspMinimal.ℓ2) 0 = 0 at h0
    rw [lp.single_apply_self] at h0
    exact one_ne_zero h0
  obtain ⟨hC,eq⟩ := FieldMultiplication.invariant_is_cut μ π.localClosure a ht hP hproj heq e he
  rw [eq] at hP ⊢
  exact Tolerance.cut_trivial_of_ergodic hJ μ hn hz e he hC hP

open MeasureTheory in
set_option maxHeartbeats 1500000 in
/-- The measured conclusions of the common-witness theorem for ergodic signs. -/
theorem common_witness_for_ergodic_signs
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IspMinimal.IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J) :
    let π := Tolerance.sectionRepresentation hJ
    ∃ a, π.Generates a ∧ ∀ (μ : Measure TailFlips.Signs) [IsProbabilityMeasure μ],
      (∀ t, Measure.QuasiMeasurePreserving (TailFlips.flip t) μ μ) →
      (∀ C : Set TailFlips.Signs, MeasurableSet C →
        (∀ t, (TailFlips.flip t) ⁻¹' C =ᵐ[μ] C) → μ C = 0 ∨ μ Cᶜ = 0) →
      let T := FieldMultiplication.representation μ a
      let M := bicommutant (π.localClosure.map (FieldMultiplication.representation μ))
      T ∈ M ∧ T ≠ 0 ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
        (∀ N : VonNeumannAlgebra (Lp IspMinimal.ℓ2 2 μ), T ∈ N → M ≤ N) ∧
        ∀ P ∈ M, IsStarProjection P → (1-P)*T*P = 0 → P = 0 ∨ P = 1 := by
  obtain ⟨a, _, _, gen, measured⟩ := common_witness_with_source_bounds hJ
  exact ⟨a, gen, measured⟩

open MeasureTheory in
/-- Every strictly nondegenerate binary product, with arbitrarily varying
site weights, yields a concrete measured algebra with the operator-level property. -/
theorem counterexampleIn_binary_product
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IspMinimal.IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J)
    (q : ℕ → unitInterval) (h₁ : ∀ i, BinaryProduct.yes (q i) ≠ 0)
    (h₀ : ∀ i, BinaryProduct.no (q i) ≠ 0) :
    CounterexampleIn (bicommutant ((Tolerance.sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation (BinaryProduct.signs q)))) := by
  obtain ⟨a,_,ha⟩ := common_witness_for_ergodic_signs hJ
  obtain ⟨hm,hne,hc,hq,hgen,hp⟩ := ha (BinaryProduct.signs q)
    (BinaryProduct.nonsingular_flip q h₁ h₀) (BinaryProduct.finiteFlip_null_or_conull q)
  exact ⟨_,hm,hne,hc,power_roots_tendsto_zero hq,fun N hN _ hb => hgen N hN hb,hp⟩

/-- The fair model has the counterexample and an isometry onto a proper
subspace in the very same hyperfinite algebra. -/
theorem fair_counterexample_with_proper_isometry
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IspMinimal.IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J) :
    let M := bicommutant ((Tolerance.sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation BinaryProduct.fair))
    HasFiniteDimensionalExhaustion M ∧ CounterexampleIn M ∧
      ∃ V ∈ M, star V * V = 1 ∧ V * star V ≠ 1 := by
  intro M
  let _ : TopologicalSpace.SeparableSpace IspMinimal.ℓ2 := IspMinimal.ℓ2_separable
  exact ⟨(Tolerance.sectionRepresentation hJ).hasFiniteDimensionalExhaustion _,
    counterexampleIn_fair_measured_algebra J hJ,
    Tolerance.exists_measured_proper_isometry hJ BinaryProduct.fair⟩

open MeasureTheory in
/-- There is an infinite hyperfinite measured algebra on the fair-sign space
with a quasinilpotent generator having only trivial relative invariant projections. -/
theorem exists_infinite_fair_counterexample :
    ∃ M : VonNeumannAlgebra (Lp IspMinimal.ℓ2 2 BinaryProduct.fair),
      HasFiniteDimensionalExhaustion M ∧ CounterexampleIn M ∧
        ∃ V ∈ M, star V * V = 1 ∧ V * star V ≠ 1 := by
  let B := fastBudget generationBudget
  let tower := B.signedTower (fun _ => false)
  obtain ⟨J, hJ⟩ := IspMinimal.exists_embed tower.K tower.V tower.rank_lt
  exact ⟨_, fair_counterexample_with_proper_isometry (J := J) hJ⟩

open MeasureTheory in
/-- The fair algebra for the specified tower embedding has an infinite unit
and a nonzero finite projection with an infinite-dimensional corner. -/
theorem fair_measured_factor_with_finite_corner
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IspMinimal.IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J) :
    let H := Lp IspMinimal.ℓ2 2 BinaryProduct.fair
    let M := bicommutant ((Tolerance.sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation BinaryProduct.fair))
    HasFiniteDimensionalExhaustion M ∧ HasScalarCenter M ∧ CounterexampleIn M ∧
      (∃ V ∈ M, star V * V = 1 ∧ V * star V ≠ 1) ∧
      ∃ Q : H →L[ℂ] H, Q ≠ 0 ∧ IsFiniteProjectionIn M Q ∧
        HasScalarCornerCenter M Q ∧
        ¬ FiniteDimensional ℂ (cornerSubmodule M Q) ∧
        ∀ n : ℕ, ∃ A : (Fin n → Bool) → (H →L[ℂ] H), LinearIndependent ℂ A ∧
          ∀ w, A w ∈ M ∧ Q * A w = A w ∧ A w * Q = A w := by
  intro H M
  let _ : TopologicalSpace.SeparableSpace IspMinimal.ℓ2 := IspMinimal.ℓ2_separable
  obtain ⟨exhaustion,witness,infinite⟩ := fair_counterexample_with_proper_isometry (J := J) hJ
  obtain ⟨U,mem,starU,prodU,total,_,nonzero,finite,independent⟩ := Tolerance.exists_fair_finite_corner (J := J) hJ
  have factor := hasScalarCenter_of_counterexample witness
  exact ⟨exhaustion,factor,witness,infinite,_,nonzero,finite,
    scalar_center_of_matrix_corner _ factor U _ mem starU prodU total,
    corner_not_finite_of_binary_families _ _ independent,independent⟩

open MeasureTheory in
/-- One concrete hyperfinite factor has the relative counterexample, an infinite
unit, and a nonzero finite projection whose infinite-dimensional corner has scalar center. -/
theorem exists_fair_counterexample_with_finite_corner :
    let H := Lp IspMinimal.ℓ2 2 BinaryProduct.fair
    ∃ M : VonNeumannAlgebra H,
      HasFiniteDimensionalExhaustion M ∧ HasScalarCenter M ∧ CounterexampleIn M ∧
      (∃ V ∈ M, star V * V = 1 ∧ V * star V ≠ 1) ∧
      ∃ Q : H →L[ℂ] H, Q ≠ 0 ∧ IsFiniteProjectionIn M Q ∧
        HasScalarCornerCenter M Q ∧
        ¬ FiniteDimensional ℂ (cornerSubmodule M Q) ∧
        ∀ n : ℕ, ∃ A : (Fin n → Bool) → (H →L[ℂ] H), LinearIndependent ℂ A ∧
          ∀ w, A w ∈ M ∧ Q * A w = A w ∧ A w * Q = A w := by
  intro H
  let B := fastBudget generationBudget
  let tower := B.signedTower (fun _ => false)
  obtain ⟨J,hJ⟩ := IspMinimal.exists_embed tower.K tower.V tower.rank_lt
  exact ⟨_, fair_measured_factor_with_finite_corner hJ⟩

open MeasureTheory TailFlips in
/-- For a measure on an ergodic embedded tail subrelation, the generator exists in
a saturated measured algebra and its restriction preserves the original measure class. -/
theorem counterexampleIn_saturated_signs
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IspMinimal.IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J)
    (η : Measure Signs) [IsProbabilityMeasure η] {Y : Set Signs}
    (hY : MeasurableSet Y) (hcarried : η Yᶜ = 0)
    (hpartial : ∀ C, MeasurableSet C → C ⊆ Y → η C = 0 → ∀ b : group,
      η (((fun x : Signs => b • x) ⁻¹' C) ∩ Y) = 0)
    (herg : ∀ C : Set Signs, MeasurableSet C → (∀ b : group, (fun x : Signs => b • x) ⁻¹' C = C) →
      η C = 0 ∨ η Cᶜ = 0) :
    ∃ μ : Measure Signs, IsProbabilityMeasure μ ∧ η ≪ μ.restrict Y ∧ μ.restrict Y ≪ η ∧
      CounterexampleIn (bicommutant ((Tolerance.sectionRepresentation hJ).localClosure.map
        (FieldMultiplication.representation μ))) := by
  obtain ⟨μ,hμ,h₁,h₂,hn,hz⟩ := exists_ergodic_saturation η hY hcarried hpartial herg
  let _ := hμ
  obtain ⟨a,_,ha⟩ := common_witness_for_ergodic_signs hJ
  obtain ⟨hm,hne,hc,hq,hgen,hp⟩ := ha μ hn hz
  exact ⟨μ,hμ,h₁,h₂,_,hm,hne,hc,power_roots_tendsto_zero hq,fun N hN _ hb => hgen N hN hb,hp⟩

open MeasureTheory in
open scoped BoundedContinuousFunction in
set_option maxHeartbeats 1500000 in
/-- A single norm-closed algebra and generator embed faithfully in every
ergodic quasi-invariant sign model. Each von Neumann closure has a finite
matrix exhaustion and only trivial invariant projections for this generator. -/
theorem exists_faithful_hyperfinite_family :
    let B := fastBudget generationBudget
    ∃ (π : MatrixRepresentation B ((ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2)))
      (a : π.localClosure), π.Generates a.val ∧
      ∀ (μ : Measure TailFlips.Signs) [IsProbabilityMeasure μ],
        (∀ t, Measure.QuasiMeasurePreserving (TailFlips.flip t) μ μ) →
        (∀ C : Set TailFlips.Signs, MeasurableSet C →
          (∀ t, (TailFlips.flip t) ⁻¹' C =ᵐ[μ] C) → μ C = 0 ∨ μ Cᶜ = 0) →
        let M := bicommutant (π.localClosure.map (FieldMultiplication.representation μ))
        HasFiniteDimensionalExhaustion M ∧ ∃ ι : π.localClosure →⋆ₐ[ℂ] M.toStarSubalgebra,
          Function.Injective ι ∧
          let T := (ι a).val
          T ≠ 0 ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
          (∀ N : VonNeumannAlgebra (Lp IspMinimal.ℓ2 2 μ), T ∈ N → M ≤ N) ∧
          ∀ P ∈ M, IsStarProjection P → (1-P)*T*P = 0 → P = 0 ∨ P = 1 := by
  intro B
  let tower := B.signedTower (fun _ => false)
  obtain ⟨J,hJ⟩ := IspMinimal.exists_embed tower.K tower.V tower.rank_lt
  let π := Tolerance.sectionRepresentation (B := B) (J := J) hJ
  obtain ⟨a,ha,h⟩ := common_witness_for_ergodic_signs (J := J) hJ
  have hmem : a ∈ π.localClosure := ha ▸ StarAlgebra.elemental.self_mem ℂ a
  refine ⟨π,⟨a,hmem⟩,ha,?_⟩
  intro μ _ hn hz M
  obtain ⟨ι,hi,hι⟩ := TailFlips.exists_faithful_embedding μ hn π.localClosure
  refine ⟨π.hasFiniteDimensionalExhaustion _,ι,hi,?_⟩
  dsimp only
  rw [hι]
  exact (h μ hn hz).2

/-- The norm closure of the subalgebra generated by a sequence of matrix images. -/
noncomputable abbrev CAR.matrixClosure {D : Type*} [CStarAlgebra D] {depth : ℕ → ℕ}
    (ρ : (n : ℕ) → CAR.Mat (depth n) →⋆ₐ[ℂ] D) : StarSubalgebra ℂ D :=
  (⨆ n, (ρ n).range).topologicalClosure

open MeasureTheory in
open scoped BoundedContinuousFunction in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 5500000 in
/-- One quasinilpotent contraction in the CAR algebra, presented as a cofinal binary
matrix limit, generates it and has the advertised image in every ergodic sign model.
The element and the binary matrix realization are chosen before the measure. -/
theorem exists_common_car_generator_for_ergodic_signs :
    let B := fastBudget generationBudget
    ∃ (π : MatrixRepresentation B ((ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2)))
      (a : π.localClosure) (ρ : (n : ℕ) → CAR.Mat (B.binaryDepth n) →⋆ₐ[ℂ]
        ((ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2))),
      (∀ n (x : CAR.Mat (B.binaryDepth n)), ‖ρ n x‖ = ‖x‖) ∧
      (∀ n x, ρ (n+1) (CAR.extend (B.step n (B.level n)).k x) = ρ n x) ∧
      (∀ m, ∃ n, m ≤ B.binaryDepth n) ∧
      π.localClosure = CAR.matrixClosure (depth := B.binaryDepth) ρ ∧
      ‖a.val‖ ≤ 1 ∧ Tendsto (fun n : ℕ => ‖a.val ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
      π.Generates a.val ∧
      (let M := bicommutant (π.localClosure.map (FieldMultiplication.representation BinaryProduct.fair))
       HasFiniteDimensionalExhaustion M ∧ HasScalarCenter M ∧
         (∃ V ∈ M, star V * V = 1 ∧ V * star V ≠ 1) ∧
         ∃ Q, Q ≠ 0 ∧ IsFiniteProjectionIn M Q ∧ ¬ FiniteDimensional ℂ (cornerSubmodule M Q)) ∧
      ∀ (μ : Measure TailFlips.Signs) [IsProbabilityMeasure μ],
        (∀ t, Measure.QuasiMeasurePreserving (TailFlips.flip t) μ μ) →
        (∀ C : Set TailFlips.Signs, MeasurableSet C →
          (∀ t, (TailFlips.flip t) ⁻¹' C =ᵐ[μ] C) → μ C = 0 ∨ μ Cᶜ = 0) →
        let M := bicommutant (π.localClosure.map (FieldMultiplication.representation μ))
        ∃ ι : π.localClosure →⋆ₐ[ℂ] M.toStarSubalgebra, Function.Injective ι ∧
          let T := (ι a).val
          T ≠ 0 ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
          (∀ N : VonNeumannAlgebra (Lp IspMinimal.ℓ2 2 μ), T ∈ N → M ≤ N) ∧
          ∀ P ∈ M, IsStarProjection P → (1-P)*T*P = 0 → P = 0 ∨ P = 1 := by
  intro B
  let tower := B.signedTower (fun _ => false)
  obtain ⟨J, hJ⟩ := IspMinimal.exists_embed tower.K tower.V tower.rank_lt
  let π := Tolerance.sectionRepresentation (B := B) (J := J) hJ
  obtain ⟨ρ, iso, compatible, cofinal, closure⟩ :=
    CAR.exists_compatible_binary_exhaustion π (Tolerance.sectionHom_isometric hJ)
  obtain ⟨a, contractive, radius, gen, measured⟩ := common_witness_with_source_bounds (J := J) hJ
  have mem : a ∈ π.localClosure := gen ▸ StarAlgebra.elemental.self_mem ℂ a
  obtain ⟨exhaustion, factor, _, infiniteUnit, Q, nonzero, finite, _, dim, _⟩ :=
    fair_measured_factor_with_finite_corner (J := J) hJ
  let a₀ : π.localClosure := ⟨a, mem⟩
  refine ⟨π, a₀, ρ, iso, compatible, cofinal, closure, ?_, ?_, gen, ?_, ?_⟩
  · exact contractive
  · exact power_roots_tendsto_zero radius
  · exact ⟨exhaustion, factor, infiniteUnit, Q, nonzero, finite, dim⟩
  · intro μ _ hn hz M
    obtain ⟨ι, faithful, applyι⟩ := TailFlips.exists_faithful_embedding μ hn π.localClosure
    refine ⟨ι, faithful, ?_⟩
    dsimp only
    rw [applyι]
    exact (measured μ hn hz).2

open MeasureTheory in
open scoped BoundedContinuousFunction in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1800000 in
/-- The generator in the fair measured model comes from the same norm-closed
algebra exhausted by the conventional binary matrix inclusions. The homomorphism
is faithful and its generator has the stated relative invariant-projection lattice. -/
theorem exists_fair_generator_from_binary_matrices :
    let B := fastBudget generationBudget
    ∃ (π : MatrixRepresentation B ((ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2)))
      (a : π.localClosure) (ρ : (n : ℕ) → CAR.Mat (B.binaryDepth n) →⋆ₐ[ℂ]
        ((ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2))),
      (∀ n (x : CAR.Mat (B.binaryDepth n)), ‖ρ n x‖ = ‖x‖) ∧
      (∀ n x, ρ (n+1) (CAR.extend (B.step n (B.level n)).k x) = ρ n x) ∧
      (∀ m, ∃ n, m ≤ B.binaryDepth n) ∧ π.localClosure = CAR.matrixClosure (depth := B.binaryDepth) ρ ∧
      π.Generates a.val ∧
      let M := bicommutant (π.localClosure.map (FieldMultiplication.representation BinaryProduct.fair))
      ∃ ι : π.localClosure →⋆ₐ[ℂ] M.toStarSubalgebra, Function.Injective ι ∧
        let T := (ι a).val
        T ≠ 0 ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
        (∀ N : VonNeumannAlgebra (Lp IspMinimal.ℓ2 2 BinaryProduct.fair), T ∈ N → M ≤ N) ∧
        ∀ P ∈ M, IsStarProjection P → (1-P)*T*P = 0 → P = 0 ∨ P = 1 := by
  obtain ⟨π, a, ρ, iso, compatible, cofinal, closure, _, _, gen, _, measured⟩ :=
    exists_common_car_generator_for_ergodic_signs
  refine ⟨π, a, ρ, iso, compatible, cofinal, closure, gen, ?_⟩
  exact measured BinaryProduct.fair (fun t => (BinaryProduct.fair_flip_preserving t).quasiMeasurePreserving)
    (BinaryProduct.finiteFlip_null_or_conull _)

open MeasureTheory in
/-- The reference-corner identification and the invariant-projection
counterexample concern the same fair representation of the budgeted tower. -/
theorem fair_counterexample_with_tracial_GNS_corner
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IspMinimal.IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J) :
    letI : TopologicalSpace.SeparableSpace IspMinimal.ℓ2 := IspMinimal.ℓ2_separable
    let M := bicommutant ((Tolerance.sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation BinaryProduct.fair))
    HasFiniteDimensionalExhaustion M ∧ HasScalarCenter M ∧ CounterexampleIn M ∧
      Tolerance.HasFairTracialGNSCorner hJ := by
  intro M
  let _ : TopologicalSpace.SeparableSpace IspMinimal.ℓ2 := IspMinimal.ℓ2_separable
  have fair := fair_measured_factor_with_finite_corner hJ
  exact ⟨fair.1, fair.2.1, fair.2.2.1, Tolerance.exists_fair_tracial_GNS_corner hJ⟩

/-- A faithful spatial realization of a specified source element. The formula
for every source element identifies the embedding with the given representation
followed by the same unitary conjugation. -/
def HasSpatialGeneratorImage {D K : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : D →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : D) (A : VonNeumannAlgebra K) : Prop :=
  ∃ (e : H ≃ₗᵢ[ℂ] K) (ι : D →⋆ₐ[ℂ] A.toStarSubalgebra), Function.Injective ι ∧
    (∀ b, (ι b).val = e.conjStarAlgEquiv (ρ b)) ∧ IsCounterexampleIn A (ι a).val

/-- Transport the embedding and its specified generator together. -/
theorem hasSpatialGeneratorImage_of_equivalence {D K : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : D →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : D) (M : VonNeumannAlgebra H) (A : VonNeumannAlgebra K)
    (e : H ≃ₗᵢ[ℂ] K) (full : M = pullVonNeumann e.conjStarAlgEquiv A)
    (faithful : Function.Injective ρ) (mem : ∀ b, ρ b ∈ M) (ha : IsCounterexampleIn M (ρ a)) :
    HasSpatialGeneratorImage ρ a A := by
  have hm (T : H →L[ℂ] H) : T ∈ M ↔ e.conjStarAlgEquiv T ∈ A := by rw [full]; rfl
  let into := e.conjStarAlgEquiv.toStarAlgHom.comp ρ
  let ι := into.codRestrict A.toStarSubalgebra (fun b => (hm _).mp (mem b))
  refine ⟨e,ι,?_,fun _ => rfl,isCounterexampleIn_of_spatial_equivalence e M A hm ha⟩
  intro b c heq
  exact faithful (e.conjStarAlgEquiv.injective (congrArg (fun x : A.toStarSubalgebra => x.val) heq))

open MeasureTheory in
open scoped BoundedContinuousFunction in
set_option maxHeartbeats 1500000 in
/-- The source element and its image in the fair model, before choosing
the spatial coordinates of the target. -/
theorem fair_source_witness
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IspMinimal.IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J) :
    let π := Tolerance.sectionRepresentation hJ
    let μ := BinaryProduct.fair
    let M := bicommutant (π.localClosure.map (FieldMultiplication.representation μ))
    let r := (FieldMultiplication.representation μ).comp π.localClosure.subtype
    ∃ a : π.localClosure, ‖a.val‖ ≤ 1 ∧ spectralRadius ℂ a.val = 0 ∧ π.Generates a.val ∧
      Function.Injective r ∧ (∀ b, r b ∈ M) ∧ IsCounterexampleIn M (r a) := by
  intro π μ M r
  obtain ⟨a,bound,radius,gen,measured⟩ := common_witness_with_source_bounds (J := J) hJ
  let a₀ : π.localClosure := ⟨a,gen ▸ StarAlgebra.elemental.self_mem ℂ a⟩
  have hn := fun t => (BinaryProduct.fair_flip_preserving t).quasiMeasurePreserving
  have faithful := TailFlips.faithful_sign_representation (H := IspMinimal.ℓ2) μ hn
  refine ⟨a₀,bound,radius,gen,fun _ _ h => Subtype.ext (faithful h),?_,?_⟩
  · exact fun b => ((bicommutant_le_iff _ M).mp le_rfl) ⟨b.val,b.property,rfl⟩
  · obtain ⟨mem,ne,norm,r₀,genM,lat⟩ := measured μ hn (BinaryProduct.finiteFlip_null_or_conull _)
    exact ⟨mem,ne,norm,power_roots_tendsto_zero r₀,fun N hN _ hb => genM N hN hb,lat⟩

open MeasureTheory in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1800000 in
/-- The tracial GNS amplification and the faithful measured image of the
common CAR generator are realized on the same tower and for the same measure. -/
def HasCommonGeneratorInTracialAmplification
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IspMinimal.IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J) : Prop :=
  letI : TopologicalSpace.SeparableSpace IspMinimal.ℓ2 := IspMinimal.ℓ2_separable
  let π := Tolerance.sectionRepresentation hJ
  let μ := BinaryProduct.fair
  let M := bicommutant (π.localClosure.map (FieldMultiplication.representation μ))
  let r := (FieldMultiplication.representation μ).comp π.localClosure.subtype
  Tolerance.HasFairSpatialTracialGNS hJ ∧
    ∃ a : π.localClosure, ‖a.val‖ ≤ 1 ∧ spectralRadius ℂ a.val = 0 ∧ π.Generates a.val ∧
      Function.Injective r ∧ (∀ b, r b ∈ M) ∧ IsCounterexampleIn M (r a)

open MeasureTheory in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1800000 in
/-- The unitary for the tracial GNS amplification and the generator witness
refer to exactly the same measured algebra. The transport theorem above
applies to these data. -/
theorem common_generator_in_tracial_amplification
    {J : ∀ n, ((fastBudget generationBudget).level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2}
    (hJ : IspMinimal.IsEmbed ((fastBudget generationBudget).signedTower (fun _ => false)).V J) :
    HasCommonGeneratorInTracialAmplification hJ := by
  let _ : TopologicalSpace.SeparableSpace IspMinimal.ℓ2 := IspMinimal.ℓ2_separable
  unfold HasCommonGeneratorInTracialAmplification
  intro π μ M r
  constructor
  · exact Tolerance.fair_spatial_tracial_GNS_exists hJ
  · exact fair_source_witness (J := J) hJ

/-- An embedding of the tower and a common source generator with the spatial
property exist without a choice of input representation. -/
theorem exists_common_generator_in_tracial_amplification :
    let B := fastBudget generationBudget
    ∃ (J : ∀ n, (B.level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2)
      (hJ : IspMinimal.IsEmbed (B.signedTower (fun _ => false)).V J),
      HasCommonGeneratorInTracialAmplification hJ := by
  intro B
  let tower := B.signedTower (fun _ => false)
  obtain ⟨J,hJ⟩ := IspMinimal.exists_embed tower.K tower.V tower.rank_lt
  exact ⟨J,hJ,common_generator_in_tracial_amplification hJ⟩

universe uTarget

open MeasureTheory in
open scoped BoundedContinuousFunction in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 3000000 in
/-- One CAR generator works in every normal isomorphic image of every
ergodic quasi-invariant sign model. The same tower identifies the fair model
as the countable tracial amplification. Classification supplies the normal
isomorphism to each prescribed hyperfinite type II-infinity factor with separable predual. -/
theorem exists_common_car_generator_for_normal_targets :
    letI : TopologicalSpace.SeparableSpace IspMinimal.ℓ2 := IspMinimal.ℓ2_separable
    let B := fastBudget generationBudget
    ∃ (J : ∀ n, (B.level n).K →ₗᵢ[ℂ] IspMinimal.ℓ2)
      (hJ : IspMinimal.IsEmbed (B.signedTower (fun _ => false)).V J),
      let π := Tolerance.sectionRepresentation hJ
      let μ := BinaryProduct.fair
      let M := bicommutant (π.localClosure.map (FieldMultiplication.representation μ))
      ∃ (a : π.localClosure) (ρ : (n : ℕ) → CAR.Mat (B.binaryDepth n) →⋆ₐ[ℂ]
        ((ℕ → Bool) →ᵇ (IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2))),
        (∀ n (x : CAR.Mat (B.binaryDepth n)), ‖ρ n x‖ = ‖x‖) ∧
        (∀ n x, ρ (n+1) (CAR.extend (B.step n (B.level n)).k x) = ρ n x) ∧
        (∀ m, ∃ n, m ≤ B.binaryDepth n) ∧ π.localClosure = CAR.matrixClosure (depth := B.binaryDepth) ρ ∧
        π.Generates a.val ∧ ‖a‖ ≤ 1 ∧
        Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
        TopologicalSpace.SeparableSpace (Lp IspMinimal.ℓ2 2 μ) ∧ Tolerance.HasFairSpatialTracialGNS hJ ∧
        (HasFiniteDimensionalExhaustion M ∧ HasScalarCenter M ∧
          (∃ V ∈ M, star V * V = 1 ∧ V * star V ≠ 1) ∧
          ∃ Q, Q ≠ 0 ∧ IsFiniteProjectionIn M Q ∧ ¬ FiniteDimensional ℂ (cornerSubmodule M Q)) ∧
        ∀ (ν : Measure TailFlips.Signs) [IsProbabilityMeasure ν],
          (∀ t, Measure.QuasiMeasurePreserving (TailFlips.flip t) ν ν) →
          (∀ C : Set TailFlips.Signs, MeasurableSet C →
            (∀ t, (TailFlips.flip t) ⁻¹' C =ᵐ[ν] C) → ν C = 0 ∨ ν Cᶜ = 0) →
          let L := bicommutant (π.localClosure.map (FieldMultiplication.representation ν))
          ∃ ι : π.localClosure →⋆ₐ[ℂ] L.toStarSubalgebra, Function.Injective ι ∧
          (∀ b, (ι b).val = FieldMultiplication.representation ν b.val) ∧ IsCounterexampleIn L (ι a).val ∧
          ∀ (K : Type uTarget) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
            (N : VonNeumannAlgebra K) (e : L.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra),
            Continuous[algebraUltraweakTopology L, algebraUltraweakTopology N] e →
              Function.Injective (e.toStarAlgHom.comp ι) ∧ IsCounterexampleIn N (e (ι a)).val := by
  let _ : TopologicalSpace.SeparableSpace IspMinimal.ℓ2 := IspMinimal.ℓ2_separable
  let B := fastBudget generationBudget
  let tower := B.signedTower (fun _ => false)
  obtain ⟨J,hJ⟩ := IspMinimal.exists_embed tower.K tower.V tower.rank_lt
  refine ⟨J,hJ,?_⟩
  intro π μ M
  obtain ⟨a,bound,radius,gen,measured⟩ := common_witness_with_source_bounds (J := J) hJ
  let a₀ : π.localClosure := ⟨a,gen ▸ StarAlgebra.elemental.self_mem ℂ a⟩
  obtain ⟨ρ,iso,compatible,cofinal,dense⟩ :=
    CAR.exists_compatible_binary_exhaustion π (Tolerance.sectionHom_isometric hJ)
  obtain ⟨exhaustion,factor,_,infiniteUnit,Q,nonzero,finite,_,dim,_⟩ :=
    fair_measured_factor_with_finite_corner (J := J) hJ
  have separable : TopologicalSpace.SeparableSpace (Lp IspMinimal.ℓ2 2 BinaryProduct.fair) := by
    let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    infer_instance
  refine ⟨a₀,ρ,iso,compatible,cofinal,dense,gen,bound,power_roots_tendsto_zero radius,
    separable,Tolerance.fair_spatial_tracial_GNS_exists hJ,
    ⟨exhaustion,factor,infiniteUnit,Q,nonzero,finite,dim⟩,?_⟩
  intro ν _ hn hz L
  obtain ⟨ι,inj,action⟩ := TailFlips.exists_faithful_embedding ν hn π.localClosure
  obtain ⟨mem,ne,contractive,quasi,generates,lattice⟩ := measured ν hn hz
  have witness : IsCounterexampleIn L (ι a₀).val := by
    rw [action]
    exact ⟨mem,ne,contractive,power_roots_tendsto_zero quasi,fun N hN _ hb => generates N hN hb,lattice⟩
  refine ⟨ι,inj,action,witness,?_⟩
  intro K _ _ _ N e he
  exact ⟨e.injective.comp inj, isCounterexampleIn_of_normal_isomorphism e he (ι a₀) witness⟩

end InvariantProjections
