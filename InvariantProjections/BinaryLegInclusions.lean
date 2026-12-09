import InvariantProjections.ReferencePrefix

namespace InvariantProjections.Tolerance
open IspMinimal TailBasis ContinuousLinearMap
open scoped Classical InnerProductSpace
noncomputable section

variable (B : Tolerance)

private theorem binaryUnit_append (n : ℕ) (u v : Fin n → Bool) (c : Bool)
    (w : Prefix B.Letters n) (l : B.Letters n) :
    B.binaryUnit (n+1) (Fin.snoc u c) (Fin.snoc v c) (B.wordBasis (n+1) (append n w l)) =
      if (fun i => (w i).1) = v ∧ l.1 = c then
        B.wordBasis (n+1) (append n (fun i => (u i,(w i).2)) (c,l.2)) else 0 := by
  have bits : (fun i => ((append n w l) i).1) = Fin.snoc (fun i => (w i).1) l.1 := by
    funext i
    cases i using Fin.lastCases <;> simp [append]
  have repl : ((fun i => (Fin.snoc (α := fun _ : Fin (n+1) => Bool) u c i,
      ((append n w l) i).2)) : Prefix B.Letters (n+1)) =
      append (D := B.Letters) n (fun i => (u i,(w i).2)) (c,l.2) := by
    funext i
    cases i using Fin.lastCases <;> simp [append]
  simp only [B.binaryUnit_word, bits, Fin.snoc_inj, repl]

/-- At the next level a binary matrix unit is the sum of its two equal-suffix
extensions. This is the one-site CAR inclusion on the binary factor. -/
theorem inclusion_binaryUnit (n : ℕ) (u v : Fin n → Bool) :
    B.inclusion n (B.binaryUnit n u v) =
      B.binaryUnit (n+1) (Fin.snoc u false) (Fin.snoc v false) +
      B.binaryUnit (n+1) (Fin.snoc u true) (Fin.snoc v true) := by
  apply ContinuousLinearMap.coe_injective
  apply (B.wordBasis (n+1)).toBasis.ext
  intro w
  let p := Fin.init w
  let l := w (Fin.last n)
  have whole : append n p l = w := Fin.snoc_init_self w
  have left : B.inclusion n (B.binaryUnit n u v) (B.wordBasis (n+1) (append n p l)) =
      if (fun i => (p i).1) = v then B.wordBasis (n+1) (append n (fun i => (u i,(p i).2)) l) else 0 := by
    rw [B.wordBasis_append]
    change lift _ (B.binaryUnit n u v) (slotVector _ _) = _
    rw [slotVector_lift, B.binaryUnit_word]
    split
    · exact (B.wordBasis_append n _ _).symm
    · apply PiLp.ext
      intro i
      change _ • (0 : (B.level n).K) = 0
      exact smul_zero _
  change B.inclusion n (B.binaryUnit n u v) (B.wordBasis (n+1) w) =
    B.binaryUnit (n+1) (Fin.snoc u false) (Fin.snoc v false) (B.wordBasis (n+1) w) +
    B.binaryUnit (n+1) (Fin.snoc u true) (Fin.snoc v true) (B.wordBasis (n+1) w)
  rw [← whole, left, B.binaryUnit_append, B.binaryUnit_append]
  rcases l with ⟨c, k⟩
  cases c <;> by_cases h : (fun i => (p i).1) = v <;> simp [h]

/-- A binary-prefix operation at any earlier level commutes with an arbitrary
complementary matrix unit at the later level. -/
theorem inclusion_binary_aux_commute {n m : ℕ} (hn : n ≤ m) (u v : Fin n → Bool) (a b : B.Aux m) :
    Commute (B.inclusionTo hn (B.binaryUnit n u v)) (B.auxUnit m a b) := by
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [B.inclusionTo_self]
    exact B.binary_aux_commute m u v a b
  | of_succ k hk ih =>
    have eq := congrArg (fun f : B.Mat k →⋆ₐ[ℂ] B.Mat m => f (B.binaryUnit k u v))
      (B.inclusionTo_comp hk)
    rw [← eq,StarAlgHom.comp_apply,B.inclusion_binaryUnit,map_add]
    exact (ih (Fin.snoc u false) (Fin.snoc v false)).add_left (ih (Fin.snoc u true) (Fin.snoc v true))

/-- At one level the binary matrix units multiply with their usual ordered
row and column indices. -/
theorem binaryUnit_mul (n : ℕ) (u v w z : Fin n → Bool) :
    B.binaryUnit n u v * B.binaryUnit n w z = if v = w then B.binaryUnit n u z else 0 := by
  apply ContinuousLinearMap.coe_injective
  apply (B.wordBasis n).toBasis.ext
  intro t
  change B.binaryUnit n u v (B.binaryUnit n w z (B.wordBasis n t)) = _
  rw [B.binaryUnit_word]
  by_cases h : (fun i => (t i).1) = z
  · rw [ite_eq_left h,B.binaryUnit_word]
    by_cases hv : v = w
    · subst w
      simp [h,B.binaryUnit_word]
    · simp [hv,Ne.symm hv]
  · rw [ite_eq_right h,map_zero]
    split <;> simp [B.binaryUnit_word,h]

/-- The sum of all binary diagonal matrix units at a level is the identity. -/
theorem sum_binaryUnit_diag (n : ℕ) : ∑ u : Fin n → Bool, B.binaryUnit n u u = 1 := by
  apply ContinuousLinearMap.coe_injective
  apply (B.wordBasis n).toBasis.ext
  intro t
  let w : Fin n → Bool := fun i => (t i).1
  change (∑ u, B.binaryUnit n u u) (B.wordBasis n t) = B.wordBasis n t
  rw [sum_apply, Finset.sum_eq_single w]
  · rw [B.binaryUnit_word,ite_eq_left rfl]
  · intro u _ hu
    rw [B.binaryUnit_word,ite_eq_right (Ne.symm hu)]
  · simp

/-- Taking adjoints exchanges the binary row and column indices. -/
theorem star_binaryUnit (n : ℕ) (u v : Fin n → Bool) :
    star (B.binaryUnit n u v) = B.binaryUnit n v u := by
  let e := B.wordBasis n
  apply ContinuousLinearMap.coe_injective
  apply e.toBasis.ext
  intro t
  apply e.repr.injective
  apply PiLp.ext
  intro s
  change e.repr ((B.binaryUnit n u v).adjoint (e t)) s = e.repr (B.binaryUnit n v u (e t)) s
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,adjoint_inner_right]
  change ⟪B.binaryUnit n u v (B.wordBasis n s),B.wordBasis n t⟫_ℂ =
    ⟪B.wordBasis n s,B.binaryUnit n v u (B.wordBasis n t)⟫_ℂ
  rw [B.binaryUnit_word,B.binaryUnit_word]
  have left : (fun i : Fin n => (u i,(s i).2)) = t ↔
      (fun i => (t i).1) = u ∧ (fun i => (s i).2) = fun i => (t i).2 := by
    constructor
    · intro h
      refine ⟨funext fun i => (congrArg Prod.fst (congrFun h i)).symm, funext fun i => ?_⟩
      have hi := congrArg Prod.snd (congrFun h i)
      exact hi
    · rintro ⟨h,k⟩
      exact funext fun i => Prod.ext (congrFun h i).symm (congrFun k i)
  have right : s = (fun i : Fin n => (v i,(t i).2)) ↔
      (fun i => (s i).1) = v ∧ (fun i => (s i).2) = fun i => (t i).2 := by
    constructor
    · intro h
      refine ⟨funext fun i => congrArg Prod.fst (congrFun h i), funext fun i => ?_⟩
      have hi := congrArg Prod.snd (congrFun h i)
      exact hi
    · rintro ⟨h,k⟩
      exact funext fun i => Prod.ext (congrFun h i) (congrFun k i)
  by_cases hs : (fun i => (s i).1) = v <;> by_cases ht : (fun i => (t i).1) = u <;>
    simp [hs,ht,orthonormal_iff_ite.mp (B.wordBasis n).orthonormal,left,right]


end
end InvariantProjections.Tolerance
