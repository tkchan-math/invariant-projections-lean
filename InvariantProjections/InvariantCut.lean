import InvariantProjections.Localization

namespace InvariantProjections.FieldMultiplication
open MeasureTheory
open scoped BoundedContinuousFunction

variable {X H : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- Every invariant projection in the measured algebra is multiplication by
a single measurable indicator. The set is determined by its action on any
fixed nonzero constant field. -/
theorem invariant_is_cut (S : StarSubalgebra ℂ (X →ᵇ (H →L[ℂ] H))) (a : X →ᵇ (H →L[ℂ] H))
    (ht : ∀ x, ∀ M : Submodule ℂ H, IsClosed (M : Set H) →
      (∀ y ∈ M, a x y ∈ M) → M = ⊥ ∨ M = ⊤)
    {p : Lp H 2 μ →L[ℂ] Lp H 2 μ} (hpM : p ∈ bicommutant (S.map (representation μ)))
    (hp : IsStarProjection p) (hinv : (1-p) * representation μ a * p = 0) (e : H) (he : e ≠ 0) :
    let E := Lp.const 2 μ e
    ∃ hs : MeasurableSet {x | p E x ≠ 0}, p = cut μ hs := by
  let E := Lp.const 2 μ e
  let C := {x | p E x ≠ 0}
  have hC : MeasurableSet C := ((Lp.stronglyMeasurable (p E)).measurableSet_eq_fun stronglyMeasurable_const).compl
  have hpp (v : Lp H 2 μ) : p (p v) = p v :=
    congrArg (fun F : Lp H 2 μ →L[ℂ] Lp H 2 μ => F v) hp.isIdempotentElem.eq
  have hk (v : Lp H 2 μ) : p (v - p v) = 0 := by simp [hpp]
  have hfix (v : Lp H 2 μ) (hv : p v = v) : p (operator μ a v) = operator μ a v := by
    have h := congrArg (fun F : Lp H 2 μ →L[ℂ] Lp H 2 μ => F v) hinv
    change representation μ a (p v) - p (representation μ a (p v)) = 0 at h
    exact (sub_eq_zero.mp (hv ▸ h)).symm
  have dis (v w : Lp H 2 μ) : ∀ᵐ x ∂μ, p v x = 0 ∨ (w - p w) x = 0 :=
    disjoint_fibers_of_invariant μ a ht hp (fun _ hs => cut_commutes_bicommutant μ S hpM hs)
      hfix (p v) (w - p w) (hpp v) (hk w)
  refine ⟨hC,ContinuousLinearMap.ext fun v => Lp.ext ?_⟩
  filter_upwards [dis E v,dis v E,Lp.coeFn_sub v (p v),Lp.coeFn_sub E (p E),
    Lp.coeFn_const 2 μ e,cut_ae μ hC v] with x h₁ h₂ hv hE hconst hcut
  change E x = e at hconst
  change p v x = cut μ hC v x
  rw [hcut]
  by_cases hx : p E x = 0
  · have hne : (E - p E) x ≠ 0 := by
      rw [hE]
      change E x - p E x ≠ 0
      simpa [hx,hconst] using he
    simpa [Set.indicator,C,hx] using h₂.resolve_right hne
  · have h := h₁.resolve_left hx
    rw [hv] at h
    change v x - p v x = 0 at h
    simpa [Set.indicator,C,hx] using (sub_eq_zero.mp h).symm

end InvariantProjections.FieldMultiplication
