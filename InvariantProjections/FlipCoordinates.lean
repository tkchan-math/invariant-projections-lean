import InvariantProjections.TailBasis
import InvariantProjections.TailFlips

namespace InvariantProjections.TailFlips
open TailBasis

/-- Each binary tail word has a unique finite set of flipped coordinates. -/
def flipWord (s : Signs) (t : Finset ℕ) : Word s :=
  ⟨flip t s, ⟨t.sup id + 1, fun i hi => by
    have h : i ∉ t := fun hm => by have := Finset.le_sup (f := id) hm; simp only [id_eq] at this; omega
    simp [flip,h]⟩⟩

theorem flipWord_bijective (s : Signs) : Function.Bijective (flipWord s) := by
  constructor
  · intro t u eq
    ext i
    have h := congrArg (fun x : Word s => x.val i) eq
    change flip t s i = flip u s i at h
    by_cases ht : i ∈ t <;> by_cases hu : i ∈ u <;> cases hs : s i <;> simp_all [flip]
  · intro x
    obtain ⟨g,hg⟩ := (orbit_iff_eventual s x.val).mpr (by
      obtain ⟨n,hn⟩ := x.property
      exact ⟨n,fun i hi => (hn i hi).symm⟩)
    obtain ⟨t,ht⟩ := g.property
    refine ⟨t,Subtype.ext ?_⟩
    change (g.val : Equiv.Perm Signs) s = x.val at hg
    rwa [← ht] at hg

noncomputable def wordEquiv (s : Signs) : Finset ℕ ≃ Word s := Equiv.ofBijective _ (flipWord_bijective s)

end InvariantProjections.TailFlips
