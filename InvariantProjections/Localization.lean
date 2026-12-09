import InvariantProjections.FieldMultiplication
import InvariantProjections.Bicommutant
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

namespace InvariantProjections
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace BoundedContinuousFunction

noncomputable section

/-- Two vectors whose orbit matrix coefficients all vanish cannot both be nonzero
for an operator with trivial closed invariant-subspace lattice. -/
theorem zero_or_zero_of_moments {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (transitive : ∀ M : Submodule ℂ H, IsClosed (M : Set H) →
      (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤) {v w : H}
    (h : ∀ k : ℕ, ⟪w, (T ^ k) v⟫_ℂ = 0) : v = 0 ∨ w = 0 := by
  let M : Submodule ℂ H :=
    { carrier := {u | ∀ k : ℕ, ⟪w, (T ^ k) u⟫_ℂ = 0}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy k; rw [map_add, inner_add_right, hx k, hy k, add_zero]
      smul_mem' := by intro c x hx k; rw [map_smul, inner_smul_right, hx k, mul_zero] }
  have hclosed : IsClosed (M : Set H) := by
    change IsClosed {u | ∀ k : ℕ, ⟪w, (T ^ k) u⟫_ℂ = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq (continuous_const.inner (T ^ k).continuous) continuous_const
  have hstable : ∀ x ∈ M, T x ∈ M := by
    intro x hx k
    simpa only [pow_succ, mul_apply_eq_comp] using hx (k+1)
  rcases transitive M hclosed hstable with hm | hm
  · left
    have hv : v ∈ M := h
    simpa [hm] using hv
  · right
    have hw : w ∈ M := hm ▸ Submodule.mem_top
    simpa using hw 0

namespace FieldMultiplication
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : Measure X)

/-- Multiplication by the indicator of a measurable set on Hilbert-valued L². -/
def cut {s : Set X} (hs : MeasurableSet s) : Lp H 2 μ →L[ℂ] Lp H 2 μ := by
  let f (v : Lp H 2 μ) := ((Lp.memLp v).indicator hs).toLp (s.indicator fun x => v x)
  have hf (v : Lp H 2 μ) : f v =ᵐ[μ] s.indicator fun x => v x :=
    ((Lp.memLp v).indicator hs).coeFn_toLp
  let L : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ :=
    { toFun := f
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [hf (v+w), hf v, hf w, Lp.coeFn_add v w, Lp.coeFn_add (f v) (f w)]
          with x ha hb hc hd he
        by_cases hx : x ∈ s <;> simp_all [Set.indicator, Pi.add_apply]
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [hf (c • v), hf v, Lp.coeFn_smul c v, Lp.coeFn_smul c (f v)]
          with x ha hb hc hd
        by_cases hx : x ∈ s <;> simp_all [Set.indicator, Pi.smul_apply] }
  exact L.mkContinuous 1 (fun v => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf v] with x hx
    change ‖f v x‖ ≤ ‖v x‖
    rw [hx]
    by_cases hm : x ∈ s <;> simp [Set.indicator,hm])

omit [CompleteSpace H] in
theorem cut_ae {s : Set X} (hs : MeasurableSet s) (v : Lp H 2 μ) :
    cut μ hs v =ᵐ[μ] s.indicator fun x => v x := ((Lp.memLp v).indicator hs).coeFn_toLp

omit [CompleteSpace H] in
theorem inner_cut (u v : Lp H 2 μ) {s : Set X} (hs : MeasurableSet s) :
    ⟪u, cut μ hs v⟫_ℂ = ∫ x in s, ⟪u x, v x⟫_ℂ ∂μ := by
  rw [L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [cut_ae μ hs v] with x hx
  rw [hx]
  by_cases hm : x ∈ s <;> simp [Set.indicator,hm]

variable [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]

theorem cut_commutes {s : Set X} (hs : MeasurableSet s) (F : X →ᵇ (H →L[ℂ] H)) :
    Commute (cut μ hs) (representation μ F) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [cut_ae μ hs (operator μ F v), operator_ae μ F v,
    operator_ae μ F (cut μ hs v),cut_ae μ hs v] with x h1 h2 h3 h4
  change cut μ hs (operator μ F v) x = operator μ F (cut μ hs v) x
  rw [h1,h3,h4]
  by_cases hm : x ∈ s <;> simp [Set.indicator,hm,h2]

theorem cut_commutes_bicommutant (S : StarSubalgebra ℂ (X →ᵇ (H →L[ℂ] H)))
    {p : Lp H 2 μ →L[ℂ] Lp H 2 μ} (hp : p ∈ bicommutant (S.map (representation μ)))
    {s : Set X} (hs : MeasurableSet s) : Commute (cut μ hs) p := by
  rw [← SetLike.mem_coe, coe_bicommutant] at hp
  apply hp (cut μ hs)
  rintro _ ⟨F,_,rfl⟩
  exact (cut_commutes μ hs F).symm


/-- An invariant projection in the generated algebra commutes with the cut
onto every measurable set. Localizing its range against its kernel recovers
all fiberwise orbit matrix coefficients on one conull set. -/
theorem disjoint_fibers_of_invariant (a : X →ᵇ (H →L[ℂ] H))
    (ht : ∀ x, ∀ M : Submodule ℂ H, IsClosed (M : Set H) →
      (∀ y ∈ M, a x y ∈ M) → M = ⊥ ∨ M = ⊤)
    {p : Lp H 2 μ →L[ℂ] Lp H 2 μ} (hp : IsStarProjection p)
    (hloc : ∀ (s : Set X) (hs : MeasurableSet s), Commute (cut μ hs) p)
    (hinv : ∀ u, p u = u → p (operator μ a u) = operator μ a u)
    (v w : Lp H 2 μ) (hv : p v = v) (hw : p w = 0) :
    ∀ᵐ x ∂μ, v x = 0 ∨ w x = 0 := by
  let T := representation μ a
  have hpow (k : ℕ) : p ((T ^ k) v) = (T ^ k) v := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hinv _ ih
  have hae (k : ℕ) : ∀ᵐ x ∂μ, ⟪w x, (a x ^ k) (v x)⟫_ℂ = 0 := by
    let z := (T ^ k) v
    have hg := L2.integrable_inner (𝕜 := ℂ) w z
    have hz : (fun x => ⟪w x, z x⟫_ℂ) =ᵐ[μ] 0 := by
      apply hg.ae_eq_zero_of_forall_setIntegral_eq_zero
      intro s hs _
      rw [← inner_cut μ w z hs]
      have hfix : p (cut μ hs z) = cut μ hs z := by
        calc
          p (cut μ hs z) = cut μ hs (p z) := congrArg (fun F : Lp H 2 μ →L[ℂ] Lp H 2 μ => F z) (hloc s hs).eq.symm
          _ = cut μ hs z := congrArg (cut μ hs) (hpow k)
      calc
        ⟪w, cut μ hs z⟫_ℂ = ⟪w, p (cut μ hs z)⟫_ℂ := congrArg (fun u => ⟪w,u⟫_ℂ) hfix.symm
        _ = ⟪p w, cut μ hs z⟫_ℂ := (hp.isSelfAdjoint.isSymmetric w _).symm
        _ = 0 := by rw [hw,inner_zero_left]
    have hzop : z = operator μ (a^k) v := by
      change (representation μ a ^ k) v = representation μ (a ^ k) v
      exact congrArg (fun F : Lp H 2 μ →L[ℂ] Lp H 2 μ => F v) (map_pow (representation μ) a k).symm
    filter_upwards [hz, operator_ae μ (a^k) v] with x hx hax
    change ⟪w x, z x⟫_ℂ = 0 at hx
    rwa [hzop,hax,BoundedContinuousFunction.pow_apply] at hx
  filter_upwards [eventually_countable_forall.mpr hae] with x hx
  exact zero_or_zero_of_moments (a x) (ht x) hx

/-- In a mixture of transitive continuous fibers, any invariant projection of
the generated von Neumann algebra is central. This proof uses only measurable
cuts and countably many powers. -/
theorem invariant_central (S : StarSubalgebra ℂ (X →ᵇ (H →L[ℂ] H)))
    (a : X →ᵇ (H →L[ℂ] H))
    (ht : ∀ x, ∀ M : Submodule ℂ H, IsClosed (M : Set H) →
      (∀ y ∈ M, a x y ∈ M) → M = ⊥ ∨ M = ⊤)
    {p : Lp H 2 μ →L[ℂ] Lp H 2 μ} (hpM : p ∈ bicommutant (S.map (representation μ)))
    (hp : IsStarProjection p) (hinv : (1-p) * representation μ a * p = 0) :
    ∀ b ∈ bicommutant (S.map (representation μ)), Commute p b := by
  let ρ := representation (H := H) μ
  have hpp (u : Lp H 2 μ) : p (p u) = p u :=
    congrArg (fun F : Lp H 2 μ →L[ℂ] Lp H 2 μ => F u) hp.isIdempotentElem.eq
  have hfix (u : Lp H 2 μ) (hu : p u = u) : p (operator μ a u) = operator μ a u := by
    have he := congrArg (fun F : Lp H 2 μ →L[ℂ] Lp H 2 μ => F u) hinv
    change (ρ a) (p u) - p ((ρ a) (p u)) = 0 at he
    exact (sub_eq_zero.mp (hu ▸ he)).symm
  have stable (F : X →ᵇ (H →L[ℂ] H)) : (1-p) * ρ F * p = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    let z := ρ F (p u)
    let w := z - p z
    have hw : p w = 0 := by simp [w,hpp]
    have hdis := disjoint_fibers_of_invariant μ a ht hp
      (fun _ hs => cut_commutes_bicommutant μ S hpM hs) hfix (p u) w (hpp u) hw
    have hinner : ⟪w,z⟫_ℂ = 0 := by
      rw [L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [hdis, operator_ae μ F (p u)] with x hx hz
      change ⟪w x, z x⟫_ℂ = 0
      change z x = _ at hz
      rcases hx with hx | hx <;> simp [hz,hx]
    have ho : ⟪w,p z⟫_ℂ = 0 := by
      calc
        ⟪w,p z⟫_ℂ = ⟪p w,z⟫_ℂ := (hp.isSelfAdjoint.isSymmetric w z).symm
        _ = 0 := by rw [hw,inner_zero_left]
    change w = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      ⟪w,w⟫_ℂ = ⟪w,z⟫_ℂ - ⟪w,p z⟫_ℂ := inner_sub_right _ _ _
      _ = 0 := by rw [hinner,ho,sub_zero]
  have hcentral : p ∈ Set.centralizer ((S.map ρ : StarSubalgebra ℂ _) : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) := by
    rintro _ ⟨F,_,rfl⟩
    change ρ F * p = p * ρ F
    have h1 : ρ F * p = p * ρ F * p := by
      simpa only [sub_mul,one_mul,sub_eq_zero] using stable F
    have h2 : ρ (star F) * p = p * ρ (star F) * p := by
      simpa only [sub_mul,one_mul,sub_eq_zero] using stable (star F)
    have h3 := congrArg (fun b : Lp H 2 μ →L[ℂ] Lp H 2 μ => star b) h2
    simp only [star_mul,hp.isSelfAdjoint.star_eq,← map_star,star_star] at h3
    exact h1.trans (by simpa only [mul_assoc] using h3.symm)
  intro b hb
  rw [← SetLike.mem_coe, coe_bicommutant] at hb
  exact hb p hcentral

end FieldMultiplication
end
end InvariantProjections
