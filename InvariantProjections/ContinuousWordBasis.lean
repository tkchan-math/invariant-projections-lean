import InvariantProjections.SignedWordBasis

namespace InvariantProjections.Tolerance
open IspMinimal TailBasis
open scoped InnerProductSpace Classical
noncomputable section

variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)
include hJ

set_option maxHeartbeats 1000000 in
/-- An individual moving basis vector is constant on finite sign cylinders.
The labels form one fixed set over all fibers. -/
theorem exists_continuous_fiber_basis :
    ∃ u : ∀ s : ℕ → Bool, HilbertBasis (Finset ℕ × Word (fun i => (B.site i).j)) ℂ H,
      (∀ t, Continuous (fun s => u s t)) ∧
      ∀ s t, u s t =
        signedJ (J := J) s (max (t.1.sup id + 1) (Classical.choose t.2.property))
          (B.wordBasis _ (fun i => (TailFlips.flip t.1 s i.val,t.2.val i.val))) := by
  classical
  choose b hb using exists_split_fiber_basis hJ
  let e (s : ℕ → Bool) := (TailFlips.wordEquiv s).prodCongr (Equiv.refl (Word (fun i => (B.site i).j)))
  let f (s : ℕ → Bool) := (b s : _ → H) ∘ e s
  have horth (s) : Orthonormal ℂ (f s) := (b s).orthonormal.comp (e s) (e s).injective
  have hspan (s) : ⊤ ≤ (Submodule.span ℂ (Set.range (f s))).topologicalClosure := by
    simpa [f,Set.range_comp,(e s).surjective.range_eq] using (b s).dense_span.ge
  let u (s : ℕ → Bool) := HilbertBasis.mk (horth s) (hspan s)
  have formula (s : ℕ → Bool) (t : Finset ℕ × Word (fun i => (B.site i).j)) :
      u s t = signedJ (J := J) s (max (t.1.sup id + 1) (Classical.choose t.2.property))
        (B.wordBasis _ (fun i => (TailFlips.flip t.1 s i.val,t.2.val i.val))) := by
    let n := max (t.1.sup id + 1) (Classical.choose t.2.property)
    let w : Prefix B.Letters n := fun i => (TailFlips.flip t.1 s i.val,t.2.val i.val)
    have hpad : ∀ i, (pad (B.reference s) n w).val i = (TailFlips.flip t.1 s i,t.2.val i) := by
      intro i
      by_cases hi : i < n
      · simp [pad,hi,w]
      · have h₁ : i ∉ t.1 := fun hm => by
          have hle := Finset.le_sup (f := id) hm
          have := le_max_left (t.1.sup id + 1) (Classical.choose t.2.property)
          simp only [id_eq] at hle
          omega
        have h₂ := Classical.choose_spec t.2.property i
          (le_trans (le_max_right _ _) (Nat.le_of_not_lt hi))
        simp [pad,hi,reference,TailFlips.flip,h₁,h₂]
    have heq : split s (fun i => (B.site i).j) (pad (B.reference s) n w) = e s t := by
      apply Prod.ext
      · exact Subtype.ext (funext fun i => congrArg Prod.fst (hpad i))
      · exact Subtype.ext (funext fun i => congrArg Prod.snd (hpad i))
    change (HilbertBasis.mk (horth s) (hspan s)) t = _
    rw [HilbertBasis.coe_mk]
    exact (congrArg (b s) heq.symm).trans (hb s n w)
  refine ⟨u,fun t => ?_,formula⟩
  let n := max (t.1.sup id + 1) (Classical.choose t.2.property)
  let g (w : Fin n → Bool) (i : ℕ) := if h : i < n then w ⟨i,h⟩ else false
  have hc : Continuous (fun w : Fin n → Bool => u (g w) t) := continuous_of_discreteTopology
  have hrestr : Continuous (fun s : ℕ → Bool => fun i : Fin n => s i.val) :=
    continuous_pi fun i => continuous_apply i.val
  apply (hc.comp hrestr).congr
  intro s
  have agree (i : ℕ) (hi : i < n) : g (fun j => s j.val) i = s i := by simp [g,hi]
  rw [Function.comp_apply,formula,formula]
  change J n ((B.coordinates (g (fun j => s j.val)) n) _) = J n ((B.coordinates s n) _)
  rw [B.coordinates_prefix n agree]
  apply congrArg (J n)
  apply congrArg (B.coordinates s n)
  apply congrArg (B.wordBasis n)
  funext i
  simp only [TailFlips.flip,agree i.val i.isLt]

end
end InvariantProjections.Tolerance
