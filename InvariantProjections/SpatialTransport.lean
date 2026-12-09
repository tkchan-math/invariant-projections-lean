import InvariantProjections.Bicommutant
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

namespace InvariantProjections
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Taking a commutant commutes with a bijective isomorphism of the full
operator algebras. In particular this applies to unitary conjugation. -/
private theorem preimage_centralizer (e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (S : Set (K →L[ℂ] K)) : Set.centralizer (e ⁻¹' S) = e ⁻¹' Set.centralizer S := by
  ext x
  constructor
  · intro hx y hy
    obtain ⟨a,rfl⟩ := e.surjective y
    change e a * e x = e x * e a
    exact ((map_mul e a x).symm.trans (congrArg e (hx a hy))).trans (map_mul e x a)
  · intro hx y hy
    apply e.injective
    exact ((map_mul e y x).trans (hx (e y) hy)).trans (map_mul e x y).symm

/-- A von Neumann algebra pulls back through a full operator-algebra
isomorphism. Its underlying set is the ordinary preimage. -/
noncomputable def pullVonNeumann (e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K)) (N : VonNeumannAlgebra K) :
    VonNeumannAlgebra H where
  toStarSubalgebra := N.toStarSubalgebra.comap e.toStarAlgHom
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (e ⁻¹' (N : Set _))) = e ⁻¹' (N : Set _)
    rw [preimage_centralizer,preimage_centralizer,N.centralizer_centralizer]

theorem mem_pullVonNeumann (e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K)) (N : VonNeumannAlgebra K)
    (a : H →L[ℂ] H) : a ∈ pullVonNeumann e N ↔ e a ∈ N := Iff.rfl

/-- Two spatial identifications with the same target compose to a spatial
identification of the source algebras. -/
theorem pullVonNeumann_of_common_target {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (v : H ≃ₗᵢ[ℂ] K) (u : F ≃ₗᵢ[ℂ] K)
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) (A : VonNeumannAlgebra F)
    (hv : M = pullVonNeumann v.conjStarAlgEquiv N) (hu : A = pullVonNeumann u.conjStarAlgEquiv N) :
    M = pullVonNeumann (v.trans u.symm).conjStarAlgEquiv A := by
  apply SetLike.ext
  intro T
  rw [hv, mem_pullVonNeumann, mem_pullVonNeumann, hu, mem_pullVonNeumann]
  have cancel : u.conjStarAlgEquiv ((v.trans u.symm).conjStarAlgEquiv T) = v.conjStarAlgEquiv T := by
    apply ContinuousLinearMap.ext
    intro x
    change u (u.symm (v (T (v.symm (u (u.symm x)))))) = v (T (v.symm x))
    rw [u.apply_symm_apply, u.apply_symm_apply]
  rw [cancel]

/-- An isomorphism of the ambient operator algebras that intertwines two
representations carries their bicommutants onto each other. -/
theorem bicommutant_range_eq_pull_of_intertwining {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K)) (inter : ∀ a, e (π a) = ρ a) :
    bicommutant π.range = pullVonNeumann e (bicommutant ρ.range) := by
  have genπ := (bicommutant_le_iff π.range _).mp le_rfl
  have genρ := (bicommutant_le_iff ρ.range _).mp le_rfl
  apply le_antisymm
  · apply (bicommutant_le_iff _ _).mpr
    rintro _ ⟨a,rfl⟩
    exact (mem_pullVonNeumann _ _ _).mpr ((inter a).symm ▸ genρ ⟨a,rfl⟩)
  · have reverse : bicommutant ρ.range ≤ pullVonNeumann e.symm (bicommutant π.range) := by
      apply (bicommutant_le_iff _ _).mpr
      rintro _ ⟨a,rfl⟩
      change e.symm (ρ a) ∈ bicommutant π.range
      rw [← inter, StarAlgEquiv.symm_apply_apply]
      exact genπ ⟨a,rfl⟩
    intro x hx
    have h := reverse ((mem_pullVonNeumann _ _ _).mp hx)
    change e.symm (e x) ∈ bicommutant π.range at h
    rwa [StarAlgEquiv.symm_apply_apply] at h

end InvariantProjections
