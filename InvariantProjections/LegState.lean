import InvariantProjections.LocalLegs

namespace InvariantProjections.Tolerance
open MeasureTheory IspMinimal InnerProductSpace
open scoped InnerProductSpace Classical BoundedContinuousFunction

noncomputable section

variable (B : Tolerance)

abbrev auxReference (n : ℕ) : B.Aux n := fun i => (B.site i.val).j

/-- The reference diagonal separates into a binary matrix coefficient and the
rank-one complementary reference coefficient. -/
theorem leg_reference_diagonal (n : ℕ) (u v x : Fin n → Bool) (a b : B.Aux n) :
    let r := fun i : Fin n => (x i,(B.site i.val).j)
    ⟪B.wordBasis n r,(B.binaryUnit n u v * B.auxUnit n a b) (B.wordBasis n r)⟫_ℂ =
      if a = B.auxReference n ∧ b = B.auxReference n ∧ u = v then
        (if x = v then 1 else 0) else 0 := by
  intro r
  have eq (z : Fin n → Bool) (c : B.Aux n) :
      (fun i => (z i,c i)) = r ↔ z = x ∧ c = B.auxReference n := by
    constructor
    · intro h
      exact ⟨funext fun i => congrArg Prod.fst (congrFun h i),funext fun i => congrArg Prod.snd (congrFun h i)⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  rw [B.binary_aux_product,rankOne_apply,inner_smul_right]
  simp only [orthonormal_iff_ite.mp (B.wordBasis n).orthonormal]
  change (if (fun i => (v i,b i)) = r then 1 else 0) *
    (if r = (fun i => (u i,a i)) then 1 else 0) = _
  have eq' (z : Fin n → Bool) (c : B.Aux n) :
      r = (fun i => (z i,c i)) ↔ z = x ∧ c = B.auxReference n := eq_comm.trans (eq z c)
  simp only [eq' u a,eq v b]
  by_cases ha : a = B.auxReference n <;> by_cases hb : b = B.auxReference n <;>
    by_cases hv : x = v <;> by_cases hu : u = v <;> simp_all <;> grind

variable {B} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- On products of local matrix units, the measured vector state is a binary
cylinder probability times the complementary vector state, for every sign law. -/
theorem measured_leg_state (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (n : ℕ) (u v : Fin n → Bool) (a b : B.Aux n) :
    let Ω := Lp.const 2 μ (J 0 (1 : ℂ))
    ⟪Ω,FieldMultiplication.representation μ
      (sectionHom hJ n (B.binaryUnit n u v * B.auxUnit n a b)) Ω⟫_ℂ =
      if a = B.auxReference n ∧ b = B.auxReference n ∧ u = v
        then (μ.real (BinaryProduct.readPrefix n ⁻¹' {v}) : ℂ) else 0 := by
  intro Ω
  refine (measured_reference_state hJ μ n (B.binaryUnit n u v * B.auxUnit n a b)).trans ?_
  let C := BinaryProduct.readPrefix n ⁻¹' {v}
  have hm : MeasurableSet C :=
    (measurable_pi_iff.mpr fun i : Fin n => measurable_pi_apply i.val) (measurableSet_singleton v)
  have diag (s : ℕ → Bool) : ⟪B.wordBasis n (fun i => B.reference s i),
      (B.binaryUnit n u v * B.auxUnit n a b) (B.wordBasis n (fun i => B.reference s i))⟫_ℂ =
      if a = B.auxReference n ∧ b = B.auxReference n ∧ u = v then
        (if BinaryProduct.readPrefix n s = v then 1 else 0) else 0 :=
    B.leg_reference_diagonal n u v (BinaryProduct.readPrefix n s) a b
  simp_rw [diag]
  by_cases h : a = B.auxReference n ∧ b = B.auxReference n ∧ u = v
  · simp only [ite_eq_left h]
    have hind (s : ℕ → Bool) : (if BinaryProduct.readPrefix n s = v then (1 : ℂ) else 0) =
        C.indicator (fun _ => (1 : ℂ)) s := by
      by_cases hs : BinaryProduct.readPrefix n s = v
      · rw [ite_eq_left hs,Set.indicator_of_mem (show s ∈ C from hs)]
      · rw [ite_eq_right hs,Set.indicator_of_notMem (show s ∉ C from hs)]
    simp_rw [hind]
    rw [integral_indicator_const _ hm]
    simp [C]
  · simp [h]

end
end InvariantProjections.Tolerance
