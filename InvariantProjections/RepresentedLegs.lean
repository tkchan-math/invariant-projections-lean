import InvariantProjections.LocalLegs
import InvariantProjections.ContinuousFamily

namespace InvariantProjections.MatrixRepresentation

variable {B : Tolerance} {A : Type*} [CStarAlgebra A] (π : MatrixRepresentation B A)

/-- A norm-closed subalgebra contains the represented inductive limit precisely
when it contains the matrix units from both tensor factors at every level. -/
theorem localClosure_le_iff_legs (S : StarSubalgebra ℂ A) (hc : IsClosed (S : Set A)) :
    π.localClosure ≤ S ↔
      (∀ n u v, π.map n (B.binaryUnit n u v) ∈ S) ∧
      (∀ n a b, π.map n (B.auxUnit n a b) ∈ S) := by
  constructor
  · intro h
    have mem (n : ℕ) (a : B.Mat n) : π.map n a ∈ S := by
      apply h
      apply StarSubalgebra.le_topologicalClosure
      exact (le_iSup (fun m => (π.map m).range) n) ⟨a,rfl⟩
    exact ⟨fun n u v => mem n _,fun n a b => mem n _⟩
  · rintro ⟨hb,ha⟩
    apply StarSubalgebra.topologicalClosure_minimal _ hc
    apply iSup_le
    rintro n _ ⟨x,rfl⟩
    change x ∈ S.comap (π.map n)
    rw [B.local_matrices_generated_by_legs n (S.comap (π.map n)) (hb n) (ha n)]
    trivial

end InvariantProjections.MatrixRepresentation
