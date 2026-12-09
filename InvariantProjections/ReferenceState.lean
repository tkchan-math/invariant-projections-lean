import InvariantProjections.PrefixIntegral
import InvariantProjections.SignedWordBasis
import InvariantProjections.FieldMultiplication

namespace InvariantProjections.Tolerance
open IspMinimal TailBasis MeasureTheory
open scoped InnerProductSpace BoundedContinuousFunction

noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

omit [CompleteSpace H] in
theorem reference_vector_norm (J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H) : ‖J 0 (1 : ℂ)‖ = 1 := by
  let J₀ : ℂ →ₗᵢ[ℂ] H := J 0
  exact (J₀.norm_map (1 : ℂ)).trans (norm_one : ‖(1 : ℂ)‖ = 1)

omit [CompleteSpace H] in
theorem reference_section_norm (J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H)
    (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    ‖Lp.const 2 μ (J 0 (1 : ℂ))‖ = 1 := by
  rw [Lp.norm_const _ _ _ (by norm_num), reference_vector_norm J]
  simp

include hJ in
/-- The field of tensor reference vectors is the same vector of H in the
simultaneous realization. Its expression at level n uses the signed word. -/
theorem reference_vector_at_level (s : ℕ → Bool) (n : ℕ) :
    signedJ (J := J) s n (B.wordBasis n (fun i => B.reference s i)) = J 0 (1 : ℂ) := by
  induction n with
  | zero =>
    exact congrArg (fun v : ℂ => J 0 v) (FiniteDimensional.orthonormalBasisSingleton_apply
      (ι := Prefix B.Letters 0) (𝕜 := ℂ) (Module.finrank_self ℂ)
      (v := (1 : ℂ)) (show ‖(1 : ℂ)‖ = 1 from norm_one) _)
  | succ n ih =>
    have eq : (fun i : Fin (n+1) => B.reference s i) =
        append n (fun i => B.reference s i) (B.reference s n) :=
      (Fin.snoc_init_self (q := fun i : Fin (n+1) => B.reference s i)).symm
    rw [eq,B.wordBasis_reference]
    exact ((signedJ_embed hJ s).comp n _).trans ih

/-- For each finite matrix and every sign measure, the vector state of the
actual measured representation is the integral of its reference-word diagonal. -/
theorem measured_reference_state (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (n : ℕ) (A : B.Mat n) :
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    ⟪Ω,FieldMultiplication.representation μ (sectionHom hJ n A) Ω⟫_ℂ =
      ∫ s, ⟪B.wordBasis n (fun i => B.reference s i),
        A (B.wordBasis n (fun i => B.reference s i))⟫_ℂ ∂μ := by
  let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
  change ⟪Ω,FieldMultiplication.representation μ (sectionHom hJ n A) Ω⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (J 0 (1 : ℂ)),FieldMultiplication.operator_ae μ (sectionHom hJ n A) Ω]
    with s hs hA
  change ⟪Ω s,FieldMultiplication.operator μ (sectionHom hJ n A) Ω s⟫_ℂ = _
  have href : Ω s = signedJ (J := J) s n (B.wordBasis n (fun i => B.reference s i)) :=
    hs.trans (reference_vector_at_level hJ s n).symm
  rw [hA,href,sectionHom_action,(signedJ (J := J) s n).inner_map_map]

/-- The vector state for arbitrary binary product weights is the diagonal
product state on the binary slots and the reference vector state on the complementary slots. -/
theorem product_reference_state (p : ℕ → unitInterval) (n : ℕ) (A : B.Mat n) :
    let μ := BinaryProduct.signs p
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    let v (w : Fin n → Bool) := B.wordBasis n (fun i => (w i,(B.site i.val).j))
    ⟪Ω,FieldMultiplication.representation μ (sectionHom hJ n A) Ω⟫_ℂ =
      ∑ w : Fin n → Bool, (∏ i : Fin n, if w i then (unitInterval.toNNReal (p i.val) : ENNReal)
        else (unitInterval.toNNReal (unitInterval.symm (p i.val)) : ENNReal)).toReal • ⟪v w,A (v w)⟫_ℂ := by
  let v (w : Fin n → Bool) := B.wordBasis n (fun i => (w i,(B.site i.val).j))
  have e := (measured_reference_state hJ (BinaryProduct.signs p) n A).trans
    (BinaryProduct.integral_prefix _ n (fun w => ⟪v w,A (v w)⟫_ℂ))
  simpa only [BinaryProduct.product_prefix_mass] using e

/-- The fair model's vector state on every local matrix is the uniform
average over the binary words at the fixed complementary reference coordinate. -/
theorem fair_reference_state (n : ℕ) (A : B.Mat n) :
    let μ := BinaryProduct.signs (fun _ => BinaryProduct.half)
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    let v (w : Fin n → Bool) := B.wordBasis n (fun i => (w i,(B.site i.val).j))
    ⟪Ω,FieldMultiplication.representation μ (sectionHom hJ n A) Ω⟫_ℂ =
      ∑ w : Fin n → Bool, ((2⁻¹ : ENNReal)^n).toReal • ⟪v w,A (v w)⟫_ℂ := by
  let μ := BinaryProduct.signs (fun _ => BinaryProduct.half)
  let v (w : Fin n → Bool) := B.wordBasis n (fun i => (w i,(B.site i.val).j))
  exact (measured_reference_state hJ μ n A).trans
    (BinaryProduct.fair_prefix_integral n (fun w => ⟪v w,A (v w)⟫_ℂ))

end
end InvariantProjections.Tolerance
