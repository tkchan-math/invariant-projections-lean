import InvariantProjections.DyadicSizes
import InvariantProjections.ContinuousFamily

namespace InvariantProjections.CAR
open IspMinimal
noncomputable section

abbrev Words (m : ℕ) := Fin m → Bool
abbrev Space (m : ℕ) := EuclideanSpace ℂ (Words m)
abbrev Mat (m : ℕ) := Space m →L[ℂ] Space m

/-- Append the new binary coordinates after the old ones. -/
private def joinIndex (m k : ℕ) : (Σ _ : Words k, Words m) ≃ Words (m+k) :=
  (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans (Fin.appendEquiv m k))

/-- Regroup the last `k` bits of a binary word as the index of a Hilbert sum. -/
def split (m k : ℕ) : Space (m+k) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Words k => Space m) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (joinIndex m k).symm).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (_ : Words k) (_ : Words m) => ℂ))

private def diagonal {m k : ℕ} (A : Mat m) :
    PiLp 2 (fun _ : Words k => Space m) →L[ℂ] PiLp 2 (fun _ : Words k => Space m) :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Words k => Space m)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : Words k => A.comp (PiLp.proj 2 (fun _ : Words k => Space m) i)))

/-- The conventional inclusion of binary matrix algebras applies the earlier
matrix separately on each suffix of the appended tensor sites. -/
def extend {m : ℕ} (k : ℕ) (A : Mat m) : Mat (m+k) :=
  (split m k).symm.conjStarAlgEquiv (diagonal A)

theorem split_extend {m : ℕ} (k : ℕ) (A : Mat m) (x : Space (m+k)) (w : Words k) :
    split m k (extend k A x) w = A (split m k x w) := by
  change split m k ((split m k).symm (diagonal A ((split m k) x))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- In matrix coordinates the inclusion sends `A` to `A ⊗ I`. -/
theorem extend_entry {m : ℕ} (k : ℕ) (A : Mat m) (a b : Words m) (u v : Words k) :
    extend k A (EuclideanSpace.single (Fin.append b v) (1 : ℂ)) (Fin.append a u) =
      if u = v then A (EuclideanSpace.single b (1 : ℂ)) a else 0 := by
  let x := EuclideanSpace.single (Fin.append b v) (1 : ℂ)
  have cut : split m k x u = if u = v then EuclideanSpace.single b (1 : ℂ) else 0 := by
    apply PiLp.ext
    intro i
    change x (Fin.append i u) = _
    have eq : Fin.append i u = Fin.append b v ↔ i = b ∧ u = v := by
      change (Fin.appendEquiv (α := Bool) m k) (i,u) = (Fin.appendEquiv m k) (b,v) ↔ _
      rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    by_cases h : u = v
    · rw [ite_eq_left h]
      simp only [x,PiLp.single_apply]
      exact if_congr (eq.trans (and_iff_left h)) rfl rfl
    · rw [ite_eq_right h]
      simp only [x,PiLp.single_apply,PiLp.zero_apply]
      exact ite_eq_right fun he => h (eq.mp he).2
  have entry := congrArg (fun y : Space m => y a) (split_extend k A x u)
  change extend k A x (Fin.append a u) = A (split m k x u) a at entry
  rw [entry,cut]
  by_cases h : u = v <;> simp [h]

private def slots {d k : ℕ} (hk : d+1 = 2^k) : Fin (d+1) ≃ Words k :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using hk)

private def blockCoordinates {d m k : ℕ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (e : K ≃ₗᵢ[ℂ] Space m) (hk : d+1 = 2^k) :
    Pw d K ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Words k => Space m) :=
  (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin (d+1) => e)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ (Space m) (slots hk))

private theorem block_conjugation {d m k : ℕ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (e : K ≃ₗᵢ[ℂ] Space m) (hk : d+1 = 2^k) (A : K →L[ℂ] K) (x : Pw d K)
    (w : Words k) : blockCoordinates e hk (lift d A x) w =
      e.conjStarAlgEquiv A (blockCoordinates e hk x w) := by
  let v := x ((slots hk).symm w)
  change e (A v) = e (A (e.symm (e v)))
  exact congrArg (fun z => e (A z)) (e.symm_apply_apply v).symm

/-- One compatible choice of unitary coordinates at every physical level of
the coupled-block construction. -/
def coordinates (B : Tolerance) : (n : ℕ) → (B.level n).K ≃ₗᵢ[ℂ] Space (B.binaryDepth n)
  | 0 => (OrthonormalBasis.singleton Unit ℂ).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Fintype.equivOfCardEq (α := Unit) (β := Words 0) (by simp [Words])))
  | n+1 => (blockCoordinates (coordinates B n) (B.step n (B.level n)).slots).trans
      (split (B.binaryDepth n) (B.step n (B.level n)).k).symm

/-- In these coordinates the actual matrix inclusion is exactly tensoring
with the identity on the next block of binary sites. -/
theorem coordinates_inclusion (B : Tolerance) (n : ℕ) (A : B.Mat n) :
    (coordinates B (n+1)).conjStarAlgEquiv (B.inclusion n A) =
      extend (B.step n (B.level n)).k ((coordinates B n).conjStarAlgEquiv A) := by
  let k := (B.step n (B.level n)).k
  let m := B.binaryDepth n
  let c := blockCoordinates (coordinates B n) (B.step n (B.level n)).slots
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (coordinates B (n+1)).surjective y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  apply (split m k).injective
  apply PiLp.ext
  intro w
  refine Eq.trans ?_ (split_extend k ((coordinates B n).conjStarAlgEquiv A)
    ((coordinates B (n+1)) x) w).symm
  change split m k ((split m k).symm (c (lift _ A x))) w =
    (coordinates B n).conjStarAlgEquiv A ((split m k) ((split m k).symm (c x)) w)
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  exact block_conjugation (coordinates B n) (B.step n (B.level n)).slots A x w

variable {B : Tolerance} {D : Type*} [CStarAlgebra D]

/-- The original representation written on the cofinal binary word spaces. -/
def matrixMap (π : MatrixRepresentation B D) (n : ℕ) : Mat (B.binaryDepth n) →⋆ₐ[ℂ] D :=
  (π.map n).comp (coordinates B n).conjStarAlgEquiv.symm.toStarAlgHom

theorem matrixMap_extend (π : MatrixRepresentation B D) (n : ℕ) (A : Mat (B.binaryDepth n)) :
    matrixMap π (n+1) (extend (B.step n (B.level n)).k A) = matrixMap π n A := by
  obtain ⟨X,rfl⟩ := (coordinates B n).conjStarAlgEquiv.surjective A
  refine (congrArg (matrixMap π (n+1)) (coordinates_inclusion B n X).symm).trans ?_
  change π.map (n+1) ((coordinates B (n+1)).conjStarAlgEquiv.symm
    ((coordinates B (n+1)).conjStarAlgEquiv (B.inclusion n X))) =
      π.map n ((coordinates B n).conjStarAlgEquiv.symm ((coordinates B n).conjStarAlgEquiv X))
  rw [StarAlgEquiv.symm_apply_apply,StarAlgEquiv.symm_apply_apply]
  exact π.compatible n X

/-- Passing to the conventional binary coordinates preserves every finite
matrix range and hence the norm-closed source algebra of the construction. -/
theorem localClosure_eq_binary (π : MatrixRepresentation B D) :
    π.localClosure = (⨆ n, (matrixMap π n).range).topologicalClosure := by
  have ranges (n : ℕ) : (π.map n).range = (matrixMap π n).range := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      refine ⟨(coordinates B n).conjStarAlgEquiv a,?_⟩
      exact congrArg (π.map n) ((coordinates B n).conjStarAlgEquiv.symm_apply_apply a)
    · rintro ⟨a,rfl⟩
      exact ⟨(coordinates B n).conjStarAlgEquiv.symm a,rfl⟩
  unfold MatrixRepresentation.localClosure
  simp_rw [ranges]

/-- The very same norm-closed source algebra is exhausted by faithful copies
of the conventional dyadic matrices, with the prescribed tensor inclusions. -/
theorem exists_compatible_binary_exhaustion (π : MatrixRepresentation B D)
    (isometric : ∀ n (a : B.Mat n), ‖π.map n a‖ = ‖a‖) :
    ∃ ρ : (n : ℕ) → Mat (B.binaryDepth n) →⋆ₐ[ℂ] D,
      (∀ n (x : Mat (B.binaryDepth n)), ‖ρ n x‖ = ‖x‖) ∧
      (∀ n x, ρ (n+1) (extend (B.step n (B.level n)).k x) = ρ n x) ∧
      (∀ m, ∃ n, m ≤ B.binaryDepth n) ∧
      π.localClosure = (⨆ n, (ρ n).range).topologicalClosure := by
  refine ⟨matrixMap π,?_,matrixMap_extend π,B.binaryDepth_cofinal,localClosure_eq_binary π⟩
  intro n x
  exact (isometric n _).trans (StarAlgEquiv.norm_map (coordinates B n).conjStarAlgEquiv.symm x)

end
end InvariantProjections.CAR
