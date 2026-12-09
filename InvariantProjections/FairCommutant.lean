import InvariantProjections.FairFlips
import InvariantProjections.FlipIntertwiner
import InvariantProjections.InvariantCut
import InvariantProjections.MeasuredFamily

namespace InvariantProjections.Tolerance
open IspMinimal MeasureTheory ContinuousLinearMap BinaryProduct
open scoped BoundedContinuousFunction

noncomputable section
variable {B : Tolerance} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : ∀ n, (B.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (B.signedTower (fun _ => false)).V J)

private def rightFlip (t : Finset ℕ) : Lp H 2 fair →L[ℂ] Lp H 2 fair :=
  (implementingFlip hJ t).compLpL 2 fair * pullFlip t

private theorem rightFlip_ae (t : Finset ℕ) (v : Lp H 2 fair) :
    rightFlip hJ t v =ᵐ[fair] fun s => implementingFlip hJ t (v (TailFlips.flip t s)) := by
  filter_upwards [(implementingFlip hJ t).coeFn_compLpL (p := 2) (μ := fair) (pullFlip t v),pullFlip_ae t v]
    with s h k
  exact h.trans (congrArg (implementingFlip hJ t) k)

private theorem rightFlip_local (t : Finset ℕ) (n : ℕ) (A : B.Mat n) :
    Commute (rightFlip hJ t) (FieldMultiplication.representation fair (sectionHom hJ n A)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  let F := sectionHom hJ n A
  let R := FieldMultiplication.representation fair F
  filter_upwards [rightFlip_ae hJ t (R v),FieldMultiplication.operator_ae fair F (rightFlip hJ t v),
    (fair_flip_preserving t).quasiMeasurePreserving.ae_eq_comp (FieldMultiplication.operator_ae fair F v),
    rightFlip_ae hJ t v] with s h₁ h₂ h₃ h₄
  change rightFlip hJ t (R v) s = R (rightFlip hJ t v) s
  change R (rightFlip hJ t v) s = _ at h₂
  change R v (TailFlips.flip t s) = F (TailFlips.flip t s) (v (TailFlips.flip t s)) at h₃
  rw [h₁,h₂,h₃,h₄]
  have hi := implementingFlip_intertwines hJ t (TailFlips.flip t s) n A
  rw [TailFlips.flip_twice] at hi
  exact congrArg (fun L : H →L[ℂ] H => L (v (TailFlips.flip t s))) hi

/-- The compensated sign flip belongs to the commutant of the whole fair
represented algebra. The proof passes from finite matrices to their norm closure. -/
theorem rightFlip_commutes (t : Finset ℕ) {p : Lp H 2 fair →L[ℂ] Lp H 2 fair}
    (hp : p ∈ bicommutant ((sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation fair))) :
    Commute p (rightFlip hJ t) := by
  let π := sectionRepresentation hJ
  let ρ : ((ℕ → Bool) →ᵇ (H →L[ℂ] H)) →⋆ₐ[ℂ] (Lp H 2 fair →L[ℂ] Lp H 2 fair) :=
    FieldMultiplication.representation fair
  have mono : Monotone (fun n => (π.map n).range) := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨a,rfl⟩
    exact ⟨B.inclusion n a,π.compatible n a⟩
  let C := {F : (ℕ → Bool) →ᵇ (H →L[ℂ] H) | rightFlip hJ t * ρ F = ρ F * rightFlip hJ t}
  have hρ : Continuous ρ := by
    apply AddMonoidHomClass.continuous_of_bound ρ 1
    intro F
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le ρ F
  have closed : IsClosed C := isClosed_eq (continuous_const.mul hρ) (hρ.mul continuous_const)
  have cv : (π.localClosure : Set _) ⊆ C := by
    apply closure_minimal (t := C) _ closed
    rw [StarSubalgebra.coe_iSup_of_directed mono.directed_le]
    rintro _ hx
    obtain ⟨n,a,rfl⟩ := Set.mem_iUnion.mp hx
    exact (rightFlip_local hJ t n a).eq
  rw [← SetLike.mem_coe,coe_bicommutant] at hp
  exact (hp _ (by rintro _ ⟨F,hF,rfl⟩; exact (cv hF).symm)).symm

omit [CompleteSpace H] in
private theorem cut_commutes_constant {C : Set (ℕ → Bool)} (hC : MeasurableSet C) (A : H →L[ℂ] H) :
    Commute (FieldMultiplication.cut (H := H) fair hC) (A.compLpL 2 fair) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  let P := FieldMultiplication.cut (H := H) fair hC
  filter_upwards [FieldMultiplication.cut_ae fair hC (A.compLpL 2 fair v),A.coeFn_compLpL (P v),
    A.coeFn_compLpL v,FieldMultiplication.cut_ae fair hC v] with s h₁ h₂ h₃ h₄
  change P (A.compLpL 2 fair v) s = A.compLpL 2 fair (P v) s
  change P (A.compLpL 2 fair v) s = _ at h₁
  change P v s = _ at h₄
  rw [h₁,h₂,h₄]
  by_cases hs : s ∈ C <;> simp [Set.indicator,hs,h₃]

/-- A base indicator belonging to the fair algebra has probability zero or one,
and the associated Hilbert-space projection is trivial. -/
theorem fair_cut_trivial (e : H) (he : e ≠ 0) {C : Set (ℕ → Bool)} (hC : MeasurableSet C)
    (hp : FieldMultiplication.cut (H := H) fair hC ∈ bicommutant ((sectionRepresentation hJ).localClosure.map
      (FieldMultiplication.representation fair))) :
    FieldMultiplication.cut (H := H) fair hC = 0 ∨ FieldMultiplication.cut (H := H) fair hC = 1 := by
  apply cut_trivial_of_pullFlips hC e he
  intro t
  let U := (implementingFlip hJ t).compLpL 2 fair
  have invol : U * U = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [(implementingFlip hJ t).coeFn_compLpL (U v),(implementingFlip hJ t).coeFn_compLpL v]
      with s h k
    change U (U v) s = v s
    change U (U v) s = _ at h
    change U v s = _ at k
    rw [h,k]
    exact congrArg (fun L : H →L[ℂ] H => L (v s)) (implementingFlip_squared hJ t)
  have eq : U * rightFlip hJ t = pullFlip t := by
    change U * (U * pullFlip t) = _
    rw [← mul_assoc,invol,one_mul]
  rw [← eq]
  exact (cut_commutes_constant hC _).mul_right (rightFlip_commutes hJ t hp)

end
end InvariantProjections.Tolerance
