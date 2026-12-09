import InvariantProjections.Bicommutant

namespace InvariantProjections

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Intersections of concrete von Neumann algebras, built using the
minimality of the bicommutant. -/
noncomputable def intersectVonNeumann (M P : VonNeumannAlgebra H) : VonNeumannAlgebra H :=
  bicommutant (M.toStarSubalgebra ⊓ P.toStarSubalgebra)

theorem mem_intersectVonNeumann (M P : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    a ∈ intersectVonNeumann M P ↔ a ∈ M ∧ a ∈ P := by
  constructor
  · intro ha
    exact ⟨((bicommutant_le_iff _ M).mpr inf_le_left) ha, ((bicommutant_le_iff _ P).mpr inf_le_right) ha⟩
  · intro ha
    exact ((bicommutant_le_iff _ _).mp (le_refl (intersectVonNeumann M P))) ha

/-- Normality supplies this inverse-image property for von Neumann
subalgebras. The condition applies to the isomorphism as a whole and
does not refer to any chosen generator or invariant projection. -/
def PullsBackVonNeumann {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (e : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) : Prop :=
  ∀ D : VonNeumannAlgebra K, D ≤ N → ∃ C : VonNeumannAlgebra H, C ≤ M ∧
    ∀ b : M.toStarSubalgebra, b.val ∈ C ↔ (e b).val ∈ D

/-- Generation survives an intrinsic star isomorphism with the inverse-image
property for von Neumann subalgebras. The target can act in an arbitrary
Hilbert space representation. -/
theorem generates_of_subalgebra_pullback {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (e : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (pull : PullsBackVonNeumann e)
    (a : M.toStarSubalgebra)
    (gen : ∀ P : VonNeumannAlgebra H, a.val ∈ P → M ≤ P) :
    ∀ P : VonNeumannAlgebra K, (e a).val ∈ P → N ≤ P := by
  intro P ha
  let D := intersectVonNeumann N P
  have leN : D ≤ N := fun x hx => ((mem_intersectVonNeumann N P x).mp hx).1
  obtain ⟨C,_,pre⟩ := pull D leN
  have member : a.val ∈ C := (pre a).mpr ((mem_intersectVonNeumann N P _).mpr ⟨(e a).property,ha⟩)
  intro b hb
  let y : N.toStarSubalgebra := ⟨b,hb⟩
  have image := (pre (e.symm y)).mp (gen C member (e.symm y).property)
  rw [e.apply_symm_apply] at image
  exact ((mem_intersectVonNeumann N P b).mp image).2

end InvariantProjections
