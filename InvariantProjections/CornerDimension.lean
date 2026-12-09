import InvariantProjections.Bicommutant
import Mathlib.LinearAlgebra.Dimension.Finite

namespace InvariantProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The underlying complex vector space of the corner with unit `Q`, viewed
inside the ambient operator space. -/
def cornerSubmodule (M : VonNeumannAlgebra H) (Q : H →L[ℂ] H) : Submodule ℂ (H →L[ℂ] H) where
  carrier := {A | A ∈ M ∧ Q * A = A ∧ A * Q = A}
  zero_mem' := ⟨M.zero_mem, mul_zero _, zero_mul _⟩
  add_mem' := fun ⟨hA,hL,hR⟩ ⟨hB,kL,kR⟩ =>
    ⟨M.add_mem hA hB, by rw [mul_add,hL,kL], by rw [add_mul,hR,kR]⟩
  smul_mem' := fun z _ ⟨hA,hL,hR⟩ =>
    ⟨M.toStarSubalgebra.smul_mem hA z, by rw [mul_smul_comm,hL], by rw [smul_mul_assoc,hR]⟩

/-- Independent operators for all binary prefix lengths force the corner to
be infinite-dimensional, including when its unit is a finite projection. -/
theorem corner_not_finite_of_binary_families (M : VonNeumannAlgebra H) (Q : H →L[ℂ] H)
    (families : ∀ n : ℕ, ∃ A : (Fin n → Bool) → (H →L[ℂ] H), LinearIndependent ℂ A ∧
      ∀ w, A w ∈ M ∧ Q * A w = A w ∧ A w * Q = A w) :
    ¬ FiniteDimensional ℂ (cornerSubmodule M Q) := by
  intro h
  let _ : FiniteDimensional ℂ (cornerSubmodule M Q) := h
  let n := Module.finrank ℂ (cornerSubmodule M Q)
  obtain ⟨A,indep,mem⟩ := families n
  let B (w : Fin n → Bool) : cornerSubmodule M Q := ⟨A w,mem w⟩
  have independent : LinearIndependent ℂ B := LinearIndependent.of_comp (cornerSubmodule M Q).subtype indep
  have bound : 2 ^ n ≤ n := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using independent.fintype_card_le_finrank
  exact (Nat.lt_two_pow_self (n := n)).not_ge bound

end InvariantProjections
