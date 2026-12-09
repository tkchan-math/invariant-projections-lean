import InvariantProjections.ReferenceState
import InvariantProjections.SignedIntegral
import InvariantProjections.CylinderTotality

namespace InvariantProjections.Tolerance
open IspMinimal MeasureTheory ContinuousLinearMap InnerProductSpace TailBasis BinaryProduct
open scoped Classical InnerProductSpace BoundedContinuousFunction

noncomputable section
variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- One local matrix on the reference section gives any prescribed local
output word on any collection of binary prefixes. All other fibers vanish. -/
theorem exists_local_reference_action (n : ℕ) (D : Set (Fin n → Bool))
    (w : (Fin n → Bool) → Prefix B.Letters n) :
    ∃ A : B.Mat n, ∀ s : ℕ → Bool, sectionHom hJ n A s (J 0 (1 : ℂ)) =
      if readPrefix n s ∈ D then signedJ (J := J) s n (B.wordBasis n (w (readPrefix n s))) else 0 := by
  classical
  let v (z : Fin n → Bool) : Prefix B.Letters n := fun i => (z i,(B.site i.val).j)
  let A : B.Mat n := ∑ z : Fin n → Bool, if z ∈ D then
    rankOne ℂ (B.wordBasis n (w z)) (B.wordBasis n (v z)) else 0
  refine ⟨A,fun s => ?_⟩
  let z := readPrefix n s
  have hz : (fun i : Fin n => B.reference s i.val) = v z := rfl
  have hvinj : Function.Injective v := by
    intro a b e
    exact funext fun i => congrArg Prod.fst (congrFun e i)
  have hact : A (B.wordBasis n (v z)) = if z ∈ D then B.wordBasis n (w z) else 0 := by
    dsimp only [A]
    rw [sum_apply]
    rw [Finset.sum_eq_single z]
    · by_cases hd : z ∈ D <;> simp [hd,rankOne_apply]
    · intro b _ hb
      by_cases hd : b ∈ D <;> simp [hd,rankOne_apply,orthonormal_iff_ite.mp (B.wordBasis n).orthonormal,
        hvinj.ne hb]
    · simp
  rw [← reference_vector_at_level hJ s n,hz,sectionHom_action,hact]
  change signedJ (J := J) s n (if z ∈ D then B.wordBasis n (w z) else 0) =
    if z ∈ D then signedJ (J := J) s n (B.wordBasis n (w z)) else 0
  by_cases hd : z ∈ D <;> simp [hd]

/-- One finite prefix decides membership in any given cylinder. Enlarging the
prefix therefore allows a fixed cylinder test and an arbitrary finite word change. -/
theorem cylinder_from_later_prefix {C : Set (ℕ → Bool)} (hC : C ∈ binaryCylinders) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ D : Set (Fin n → Bool), ∀ s, s ∈ C ↔ readPrefix n s ∈ D := by
  obtain ⟨a,S,_,rfl⟩ := (mem_measurableCylinders _).mp hC
  refine ⟨a.sup id + 1,fun n hn => ?_⟩
  have hi (i : a) : i.val < n := by
    have h := Finset.le_sup (f := id) i.property
    simp only [id_eq] at h
    omega
  exact ⟨{z | (fun i : a => z ⟨i.val,hi i⟩) ∈ S},fun _ => Iff.rfl⟩

private abbrev chosenLevel (t : Finset ℕ × Word (fun i => (B.site i).j)) :=
  max (t.1.sup id + 1) (Classical.choose t.2.property)

private abbrev target (s : ℕ → Bool) (t : Finset ℕ × Word (fun i => (B.site i).j)) (i : ℕ) :
    B.Letters i := (TailFlips.flip t.1 s i,t.2.val i)

include hJ in
private theorem vector_at_later (s : ℕ → Bool) (t : Finset ℕ × Word (fun i => (B.site i).j))
    {n : ℕ} (hn : chosenLevel t ≤ n) :
    signedJ (J := J) s n (B.wordBasis n (fun i => target s t i.val)) =
      signedJ (J := J) s (chosenLevel t) (B.wordBasis _ (fun i => target s t i.val)) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h₁ : n ∉ t.1 := by
      intro hm
      have hs := Finset.le_sup (f := id) hm
      have hl := (le_max_left (t.1.sup id + 1) (Classical.choose t.2.property)).trans hn
      simp only [id_eq] at hs
      omega
    have h₂ := Classical.choose_spec t.2.property n ((le_max_right _ _).trans hn)
    have eq : (fun i : Fin (n+1) => target s t i.val) =
        append n (fun i => target s t i.val) (B.reference s n) := by
      have he : target s t n = B.reference s n := by simp [target,reference,TailFlips.flip,h₁,h₂]
      rw [← he]
      exact (Fin.snoc_init_self (q := fun i : Fin (n+1) => target s t i.val)).symm
    rw [eq,B.wordBasis_reference]
    exact ((signedJ_embed hJ s).comp n _).trans ih

set_option maxHeartbeats 1500000 in
/-- In the actual measured representation the constant reference section is cyclic
for the union of finite matrix algebras, for every Borel probability on signs. -/
theorem reference_cyclic (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    let O : Set (Lp H 2 μ) := {v | ∃ (n : ℕ) (A : B.Mat n), FieldMultiplication.representation μ
      (sectionHom hJ n A) Ω = v}
    (Submodule.span ℂ O).topologicalClosure = ⊤ := by
  intro Ω O
  let K := Submodule.span ℂ O
  let I := Finset ℕ × Word (fun i => (B.site i).j)
  obtain ⟨b,_,hb,hU⟩ := exists_integral_word_coordinates hJ
  obtain ⟨U,hu⟩ := hU μ
  have dense : (K.map U.toLinearEquiv.toLinearMap).topologicalClosure = ⊤ := by
    apply BinaryProduct.cylinder_vectors_total μ
    intro C hC t
    obtain ⟨N,hN⟩ := cylinder_from_later_prefix hC
    let n := max (chosenLevel t) N
    obtain ⟨D,hD⟩ := hN n (le_max_right ..)
    let w (z : Fin n → Bool) : Prefix B.Letters n := fun i =>
      (if i.val ∈ t.1 then !(z i) else z i,t.2.val i.val)
    obtain ⟨A,hA⟩ := exists_local_reference_action hJ n D w
    let V := FieldMultiplication.representation μ (sectionHom hJ n A) Ω
    refine ⟨V,Submodule.subset_span (show V ∈ O from ⟨n,A,rfl⟩),?_⟩
    apply Lp.ext
    filter_upwards [hu V,FieldMultiplication.operator_ae μ (sectionHom hJ n A) Ω,
      Lp.coeFn_const 2 μ (J 0 (1 : ℂ)),
      (@indicatorConstLp_coeFn _ _ _ 2 μ _ C (MeasurableSet.of_mem_measurableCylinders hC)
        (measure_ne_top μ C) (lp.single 2 t (1 : ℂ) : MeasuredBasis.Coeff I))] with s h₁ h₂ h₃ h₄
    change U V s = (b s).repr (V s) at h₁
    change U V s = _
    change V s = sectionHom hJ n A s (Ω s) at h₂
    change Ω s = J 0 (1 : ℂ) at h₃
    refine Eq.trans ?_ h₄.symm
    rw [h₁,h₂,h₃,hA]
    by_cases hs : s ∈ C
    · rw [ite_eq_left ((hD s).mp hs),Set.indicator_of_mem hs]
      change (b s).repr (signedJ (J := J) s n (B.wordBasis n (fun i => target s t i.val))) = _
      rw [vector_at_later hJ s t (le_max_left ..)]
      exact ((congrArg (b s).repr (hb s t).symm).trans ((b s).repr_self t))
    · rw [ite_eq_right (fun hz => hs ((hD s).mpr hz)),Set.indicator_of_notMem hs,map_zero]
  have back := U.symm.surjective.denseRange.topologicalClosure_map_submodule
    (f := U.symm.toContinuousLinearEquiv.toContinuousLinearMap) dense
  have e : (K.map U.toLinearEquiv.toLinearMap).map
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap = K := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨U x,⟨x,hx,rfl⟩,U.symm_apply_apply x⟩
  change K.topologicalClosure = ⊤
  rw [← e]
  exact back

/-- The reference orbit under the norm-closed algebra is dense; this is the
cyclicity hypothesis in the GNS uniqueness theorem. -/
theorem reference_denseRange (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    let S := (sectionRepresentation hJ).localClosure
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    DenseRange (fun a : S => FieldMultiplication.representation μ a.val Ω) := by
  intro S Ω
  let π := (FieldMultiplication.representation (H := H) μ).comp S.subtype
  let f : S →ₗ[ℂ] Lp H 2 μ :=
    { toFun := fun a => π a Ω
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  change Dense (f.range : Set (Lp H 2 μ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  let O : Set (Lp H 2 μ) := {v | ∃ (n : ℕ) (A : B.Mat n), FieldMultiplication.representation μ
    (sectionHom hJ n A) Ω = v}
  have le : Submodule.span ℂ O ≤ f.range := by
    apply Submodule.span_le.mpr
    rintro v ⟨n,A,rfl⟩
    have hmem : sectionHom hJ n A ∈ S := by
      apply StarSubalgebra.le_topologicalClosure
      exact (le_iSup (fun m => ((sectionRepresentation hJ).map m).range) n) ⟨A,rfl⟩
    exact ⟨⟨_,hmem⟩,rfl⟩
  apply top_unique
  rw [← (show (Submodule.span ℂ O).topologicalClosure = ⊤ from reference_cyclic hJ μ)]
  exact Submodule.topologicalClosure_mono le

end
end InvariantProjections.Tolerance
