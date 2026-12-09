import InvariantProjections.TailMatrixAction
import InvariantProjections.TailFlips

namespace InvariantProjections
open IspMinimal ContinuousLinearMap
noncomputable section

/-- The coordinate unitaries multiply by independent endpoint signs at each
site. The two signs compose by exclusive-or. -/
theorem nextCoordinates_comp {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {d : ℕ} (r s : Bool) (U V : K ≃ₗᵢ[ℂ] K) (v : Pw d K) :
    nextCoordinates (d := d) (xor r s) (V.trans U) v = nextCoordinates r U (nextCoordinates s V v) := by
  apply PiLp.ext
  intro i
  change U (V ((if xor r s = true ∧ i = Fin.last d then -1 else 1 : K →L[ℂ] K) (v i))) =
    U ((if r = true ∧ i = Fin.last d then -1 else 1 : K →L[ℂ] K)
      (V ((if s = true ∧ i = Fin.last d then -1 else 1 : K →L[ℂ] K) (v i))))
  cases r <;> cases s <;> by_cases hi : i = Fin.last d <;> simp [hi]

namespace Tolerance
variable (B : Tolerance)

theorem coordinates_xor (r s : ℕ → Bool) (n : ℕ) :
    B.coordinates (fun i => xor (r i) (s i)) n = (B.coordinates s n).trans (B.coordinates r n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nextCoordinates _ (B.coordinates (fun i => xor (r i) (s i)) n) = _
    rw [ih]
    exact LinearIsometryEquiv.ext (nextCoordinates_comp (r n) (s n) _ _)

def flipMask (t : Finset ℕ) (i : ℕ) : Bool := decide (i ∈ t)

theorem coordinates_flip (s : ℕ → Bool) (t : Finset ℕ) (m : ℕ) :
    B.coordinates (TailFlips.flip t s) m = (B.coordinates s m).trans (B.coordinates (flipMask t) m) := by
  rw [← B.coordinates_xor]
  apply congrArg (fun r => B.coordinates r m)
  funext i
  by_cases h : i ∈ t <;> cases hi : s i <;> simp [flipMask,TailFlips.flip,h,hi]

def flipMatrix (t : Finset ℕ) (n : ℕ) : B.Mat n :=
  (B.coordinates (flipMask t) n).toContinuousLinearEquiv.toContinuousLinearMap

theorem flipMatrix_next (t : Finset ℕ) {n : ℕ} (hn : n ∉ t) :
    B.flipMatrix t (n+1) = B.inclusion n (B.flipMatrix t n) := by
  apply ContinuousLinearMap.ext
  intro v
  change nextCoordinates (d := (B.step n (B.level n)).d) (flipMask t n)
    (B.coordinates (flipMask t) n) v = lift _ (B.flipMatrix t n) v
  let w : Pw (B.step n (B.level n)).d (B.level n).K := v
  apply PiLp.ext
  intro i
  change B.coordinates (flipMask t) n
    ((if flipMask t n = true ∧ i = Fin.last _ then -1 else 1 : (B.level n).K →L[ℂ] (B.level n).K) (w i)) = _
  simp only [flipMask,decide_eq_true_eq,hn,false_and,ite_false]
  rfl

theorem flipMatrix_later (t : Finset ℕ) {n m : ℕ} (hn : t.sup id < n) (hm : n ≤ m) :
    B.inclusionTo hm (B.flipMatrix t n) = B.flipMatrix t m := by
  induction m, hm using Nat.le_induction with
  | base => rw [B.inclusionTo_self]; rfl
  | succ m hm ih =>
    rw [B.inclusionTo_succ hm,StarAlgHom.comp_apply,ih]
    apply (B.flipMatrix_next t _).symm
    intro h
    have hx := Finset.le_sup (f := id) h
    simp only [id_eq] at hx
    omega

variable {B} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

/-- The finite flip is implemented in the positive Hilbert space by an actual
local unitary matrix at a stage past its final flipped site. -/
def implementingFlip (t : Finset ℕ) : H →L[ℂ] H :=
  localOp hJ (t.sup id + 1) (B.flipMatrix t _)

theorem implementingFlip_signedJ (t : Finset ℕ) (s : ℕ → Bool) {m : ℕ} (hm : t.sup id < m)
    (v : (B.level m).K) :
    implementingFlip hJ t (signedJ (J := J) s m v) = signedJ (J := J) (TailFlips.flip t s) m v := by
  change localOp hJ (t.sup id + 1) (B.flipMatrix t _) (J m (B.coordinates s m v)) = _
  rw [localOp_apply hJ hm,B.flipMatrix_later t (Nat.lt_succ_self _) hm]
  change J m (B.coordinates (flipMask t) m (B.coordinates s m v)) = J m (B.coordinates (TailFlips.flip t s) m v)
  rw [B.coordinates_flip]; rfl

/-- The same finite local change intertwines the full represented matrix
action on the two fibers. -/
theorem implementingFlip_intertwines (t : Finset ℕ) (s : ℕ → Bool) (n : ℕ) (A : B.Mat n) :
    implementingFlip hJ t * sectionHom hJ n A s =
      sectionHom hJ n A (TailFlips.flip t s) * implementingFlip hJ t := by
  apply ext_later (signedJ_embed hJ s) (max n (t.sup id+1))
  intro m hm v
  have hn : n ≤ m := le_trans (le_max_left ..) hm
  have ht : t.sup id < m := le_trans (le_max_right ..) hm
  rw [← sectionHom_later hJ hn A s,← sectionHom_later hJ hn A (TailFlips.flip t s)]
  change implementingFlip hJ t (sectionHom hJ m (B.inclusionTo hn A) s (signedJ (J := J) s m v)) =
    sectionHom hJ m (B.inclusionTo hn A) (TailFlips.flip t s)
      (implementingFlip hJ t (signedJ (J := J) s m v))
  rw [sectionHom_action,implementingFlip_signedJ hJ t s ht,implementingFlip_signedJ hJ t s ht,
    sectionHom_action]

theorem implementingFlip_squared (t : Finset ℕ) :
    implementingFlip hJ t * implementingFlip hJ t = 1 := by
  let s : ℕ → Bool := fun _ => false
  apply ext_later (signedJ_embed hJ s) (t.sup id + 1)
  intro m hm v
  change implementingFlip hJ t (implementingFlip hJ t (signedJ (J := J) s m v)) = _
  rw [implementingFlip_signedJ hJ t s hm,implementingFlip_signedJ hJ t _ hm,TailFlips.flip_twice]
  rfl

end Tolerance
end
end InvariantProjections
