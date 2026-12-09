import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Prod

namespace InvariantProjections

/-- A pair of orthonormal reference vectors at a site of even dimension can
be assigned the two binary labels at the same complementary-site coordinate. -/
theorem exists_binary_site_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {k : ℕ} (h : Module.finrank ℂ E = 2*k)
    (j : Fin k) {v : Bool → E} (hv : Orthonormal ℂ v) :
    ∃ b : OrthonormalBasis (Bool × Fin k) ℂ E, ∀ s, b (s,j) = v s := by
  classical
  let S : Set (Bool × Fin k) := {i | i.2 = j}
  let f : Bool × Fin k → E := fun i => v i.1
  have horth : Orthonormal ℂ (S.domRestrict f) := by
    apply hv.comp (fun i : S => i.val.1)
    rintro ⟨⟨a,m⟩,hm⟩ ⟨⟨b,n⟩,hn⟩ hab
    have hm' : m = j := hm
    have hn' : n = j := hn
    exact Subtype.ext (Prod.ext hab (hm'.trans hn'.symm))
  obtain ⟨b,hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simpa using h)
  exact ⟨b,fun s => hb (s,j) rfl⟩

end InvariantProjections
