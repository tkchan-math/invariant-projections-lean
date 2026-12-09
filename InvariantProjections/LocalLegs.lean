import InvariantProjections.ReferenceState

namespace InvariantProjections.Tolerance
open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace Classical

noncomputable section
variable (B : Tolerance)

abbrev Aux (n : ℕ) := (i : Fin n) → Fin (B.site i.val).k
private abbrev binary {n : ℕ} (w : TailBasis.Prefix B.Letters n) : Fin n → Bool := fun i => (w i).1
private abbrev auxWord {n : ℕ} (w : TailBasis.Prefix B.Letters n) : B.Aux n := fun i => (w i).2
private abbrev merge {n : ℕ} (u : Fin n → Bool) (c : B.Aux n) : TailBasis.Prefix B.Letters n :=
  fun i => (u i,c i)

private def legOp (n : ℕ) (f : TailBasis.Prefix B.Letters n → (B.level n).K) : B.Mat n :=
  ∑ w, rankOne ℂ (f w) (B.wordBasis n w)

private theorem legOp_basis (n : ℕ) (f : TailBasis.Prefix B.Letters n → (B.level n).K)
    (w : TailBasis.Prefix B.Letters n) : B.legOp n f (B.wordBasis n w) = f w := by
  rw [legOp,sum_apply,Finset.sum_eq_single w]
  · simp [rankOne_apply]
  · intro b _ hb
    simp [rankOne_apply,orthonormal_iff_ite.mp (B.wordBasis n).orthonormal,hb]
  · simp

/-- A binary-prefix matrix unit acting identically on all complementary slots. -/
def binaryUnit (n : ℕ) (u v : Fin n → Bool) : B.Mat n :=
  B.legOp n (fun w => if B.binary w = v then B.wordBasis n (B.merge u (B.auxWord w)) else 0)

theorem binaryUnit_word (n : ℕ) (u v : Fin n → Bool) (w : TailBasis.Prefix B.Letters n) :
    B.binaryUnit n u v (B.wordBasis n w) =
      if (fun i => (w i).1) = v then B.wordBasis n (fun i => (u i,(w i).2)) else 0 :=
  B.legOp_basis n _ w

/-- A complementary-prefix matrix unit acting identically on the binary slots. -/
def auxUnit (n : ℕ) (a b : B.Aux n) : B.Mat n :=
  B.legOp n (fun w => if B.auxWord w = b then B.wordBasis n (B.merge (B.binary w) a) else 0)

private theorem ext_wordBasis {n : ℕ} {A C : B.Mat n}
    (h : ∀ w, A (B.wordBasis n w) = C (B.wordBasis n w)) : A = C := by
  exact ContinuousLinearMap.coe_injective ((B.wordBasis n).toBasis.ext h)

theorem binary_aux_commute (n : ℕ) (u v : Fin n → Bool) (a b : B.Aux n) :
    Commute (B.binaryUnit n u v) (B.auxUnit n a b) := by
  apply B.ext_wordBasis
  intro w
  change B.binaryUnit n u v (B.auxUnit n a b (B.wordBasis n w)) =
    B.auxUnit n a b (B.binaryUnit n u v (B.wordBasis n w))
  by_cases h : B.binary w = v <;> by_cases k : B.auxWord w = b <;>
    simp only [binaryUnit,auxUnit,legOp_basis,h,k,ite_true,ite_false,map_zero,
      show B.binary (B.merge (B.binary w) a) = B.binary w from rfl,
      show B.auxWord (B.merge u (B.auxWord w)) = B.auxWord w from rfl]

/-- Products of one matrix unit on each leg are the actual rank-one word matrix
units of the full local matrix algebra. -/
theorem binary_aux_product (n : ℕ) (u v : Fin n → Bool) (a b : B.Aux n) :
    B.binaryUnit n u v * B.auxUnit n a b =
      rankOne ℂ (B.wordBasis n (B.merge u a)) (B.wordBasis n (B.merge v b)) := by
  apply B.ext_wordBasis
  intro w
  have eq : B.merge v b = w ↔ B.binary w = v ∧ B.auxWord w = b := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨hv,hw⟩
      rw [← hv,← hw]
  change B.binaryUnit n u v (B.auxUnit n a b (B.wordBasis n w)) = _
  by_cases h : B.binary w = v <;> by_cases k : B.auxWord w = b <;>
    simp [binaryUnit,auxUnit,legOp_basis,rankOne_apply,orthonormal_iff_ite.mp (B.wordBasis n).orthonormal,
      eq,h,k,show B.binary (B.merge (B.binary w) a) = B.binary w from rfl]

theorem auxUnit_word (n : ℕ) (a b : B.Aux n) (w : TailBasis.Prefix B.Letters n) :
    B.auxUnit n a b (B.wordBasis n w) =
      if (fun i => (w i).2) = b then B.wordBasis n (fun i => ((w i).1,a i)) else 0 :=
  B.legOp_basis n _ w

/-- An auxiliary matrix unit changes its complementary prefix and preserves
the entire binary prefix. -/
theorem auxUnit_coefficient (n : ℕ) (a b : B.Aux n) (x y : TailBasis.Prefix B.Letters n) :
    ⟪B.wordBasis n x,B.auxUnit n a b (B.wordBasis n y)⟫_ℂ =
      if (fun i => (x i).1) = (fun i => (y i).1) ∧ (fun i => (x i).2) = a ∧
        (fun i => (y i).2) = b then 1 else 0 := by
  have eq : x = B.merge (B.binary y) a ↔ B.binary x = B.binary y ∧ B.auxWord x = a := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨h,k⟩
      exact funext fun i => Prod.ext (congrFun h i) (congrFun k i)
  by_cases h : B.auxWord y = b
  · simp only [auxUnit,legOp_basis,ite_eq_left h,orthonormal_iff_ite.mp (B.wordBasis n).orthonormal,eq]
    change (if B.binary x = B.binary y ∧ B.auxWord x = a then (1 : ℂ) else 0) =
      if B.binary x = B.binary y ∧ B.auxWord x = a ∧ B.auxWord y = b then 1 else 0
    simp [h]
  · change ⟪B.wordBasis n x,B.auxUnit n a b (B.wordBasis n y)⟫_ℂ =
      if B.binary x = B.binary y ∧ B.auxWord x = a ∧ B.auxWord y = b then 1 else 0
    simp [auxUnit,legOp_basis,h]

/-- Together the two commuting families generate the full local matrix algebra. -/
theorem local_matrices_generated_by_legs (n : ℕ) (S : StarSubalgebra ℂ (B.Mat n))
    (binary_mem : ∀ u v, B.binaryUnit n u v ∈ S)
    (aux_mem : ∀ a b, B.auxUnit n a b ∈ S) : S = ⊤ := by
  let e := B.wordBasis n
  have units (u w : TailBasis.Prefix B.Letters n) : rankOne ℂ (e u) (e w) ∈ S := by
    have m := S.mul_mem (binary_mem (B.binary u) (B.binary w)) (aux_mem (B.auxWord u) (B.auxWord w))
    rwa [B.binary_aux_product] at m
  apply top_unique
  intro A _
  have hdecomp : A = ∑ j, rankOne ℂ (A (e j)) (e j) := by
    conv_lhs => rw [← mul_one A, one_def, ← e.sum_rankOne_eq_id]
    simp only [Finset.mul_sum, ContinuousLinearMap.mul_def, comp_rankOne]
  rw [hdecomp]
  apply S.sum_mem
  intro j _
  rw [← e.sum_repr (A (e j))]
  simp only [map_sum, map_smul, sum_apply, smul_apply]
  exact S.sum_mem fun i _ => S.smul_mem (units i j) _

end
end InvariantProjections.Tolerance
