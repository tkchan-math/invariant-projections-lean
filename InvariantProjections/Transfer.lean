import Mathlib.Algebra.Star.StarProjection
import Mathlib.Order.Filter.Basic

namespace InvariantProjections

variable {A : Type*} [Ring A]

/-- The equation saying that the range of an idempotent is invariant under T. -/
theorem invariant_iff_mul_eq (T p : A) :
    (1 - p) * T * p = 0 ↔ T * p = p * T * p := by
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero]

/-- A central idempotent is invariant under any element. -/
theorem invariant_of_commute {T p : A} (hp : p * p = p) (h : Commute p T) :
    (1 - p) * T * p = 0 := by
  apply (invariant_iff_mul_eq T p).2
  rw [h.eq, mul_assoc, hp]

/-- Algebraic part of the direct-integral argument. The field assigned to an
element only needs to respect products eventually, and equality is reflected
modulo the filter. In the measured application the filter is almost everywhere.
The exceptional set may depend on the two elements being compared. -/
theorem commutes_of_ae_zero_or_one {ι : Type*} (l : Filter ι)
    {B : ι → Type*} [∀ i, Ring (B i)] (field : A → (i : ι) → B i)
    (mul_rep : ∀ a b, ∀ᶠ i in l, field (a * b) i = field a i * field b i)
    (faithful : ∀ a b, (∀ᶠ i in l, field a i = field b i) → a = b)
    {p : A} (hp : ∀ᶠ i in l, field p i = 0 ∨ field p i = 1) (a : A) :
    Commute p a := by
  apply faithful
  filter_upwards [mul_rep p a, mul_rep a p, hp] with i h₁ h₂ hi
  rcases hi with h | h <;> simp [h₁, h₂, h]

/-- Hypotheses on representatives of a decomposable operator algebra. Each
algebraic identity can have its own exceptional set. -/
structure FiberField {ι : Type*} (l : Filter ι) (A : Type*) [Ring A] [Star A]
    (B : ι → Type*) [∀ i, Ring (B i)] [∀ i, Star (B i)] where
  eval : A → (i : ι) → B i
  zero_ae : ∀ᶠ i in l, eval 0 i = 0
  one_ae : ∀ᶠ i in l, eval 1 i = 1
  sub_ae : ∀ x y, ∀ᶠ i in l, eval (x - y) i = eval x i - eval y i
  mul_ae : ∀ x y, ∀ᶠ i in l, eval (x * y) i = eval x i * eval y i
  star_ae : ∀ x, ∀ᶠ i in l, eval (star x) i = star (eval x i)
  faithful : ∀ x y, (∀ᶠ i in l, eval x i = eval y i) → x = y

/-- The invariant projections are exactly the central projections whenever
the fiber operators have only trivial invariant projections almost everywhere. -/
theorem FiberField.invariant_iff_central {ι : Type*} {l : Filter ι} [Star A]
    {B : ι → Type*} [∀ i, Ring (B i)] [∀ i, Star (B i)] (F : FiberField l A B)
    (T : A) (fibers : ∀ᶠ i in l, ∀ q : B i, IsStarProjection q →
      (1 - q) * F.eval T i * q = 0 → q = 0 ∨ q = 1)
    (p : A) (hp : IsStarProjection p) : (1 - p) * T * p = 0 ↔ ∀ b : A, Commute p b := by
  constructor
  · intro h b
    apply commutes_of_ae_zero_or_one l F.eval F.mul_ae F.faithful _ b
    filter_upwards [F.mul_ae p p, F.star_ae p, F.mul_ae ((1 - p) * T) p,
      F.mul_ae (1 - p) T, F.sub_ae 1 p, F.one_ae, F.zero_ae, fibers]
      with i hi hs hprod hmid hd h1 h0 hf
    apply hf
    · exact isStarProjection_iff'.2 ⟨by rw [← hi, hp.isIdempotentElem.eq],
        by rw [← hs, hp.isSelfAdjoint.star_eq]⟩
    · rw [← h1, ← hd, ← hmid, ← hprod, h, h0]
  · intro central
    exact invariant_of_commute hp.isIdempotentElem.eq (central T)

end InvariantProjections
