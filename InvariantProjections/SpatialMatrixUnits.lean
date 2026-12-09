import InvariantProjections.HilbertSumAmplification
import InvariantProjections.MatrixUnitDecomposition
import InvariantProjections.SpatialTransport

namespace InvariantProjections
open ContinuousLinearMap
open scoped Classical InnerProductSpace
noncomputable section

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A total system of matrix units identifies the whole algebra spatially
with the amplification of its reference corner, acting on the fixed space of
the distinguished diagonal projection. The hypothesis on the corner identifies
its operators by their zero extensions to the original Hilbert space. -/
theorem spatialAmplification_of_matrix_units (M : VonNeumannAlgebra H)
    (U : I → I → (H →L[ℂ] H)) (o : I) (Q : H →L[ℂ] H) (same : U o o = Q)
    (mem : ∀ i j, U i j ∈ M) (starU : ∀ i j, star (U i j) = U j i)
    (prodU : ∀ i j k l, U i j * U k l = if j = k then U i l else 0)
    (total : ∀ x : H, (∀ i, U i i x = 0) → x = 0) [CompleteSpace (Q-1).ker]
    (N : VonNeumannAlgebra (Q-1).ker) (P : H →L[ℂ] (Q-1).ker) (hP : ∀ x, (P x).val = Q x)
    (corner : ∀ Y : (Q-1).ker →L[ℂ] (Q-1).ker, Y ∈ N ↔ (Q-1).ker.subtypeL.comp (Y.comp P) ∈ M) :
    ∃ e : H ≃ₗᵢ[ℂ] lp (fun _ : I => (Q-1).ker) 2,
      (∀ i (x : (Q-1).ker), e.symm (lp.single 2 i x) = U i o x) ∧
      M = pullVonNeumann e.conjStarAlgEquiv (spatialAmplification I N) := by
  let K := (Q-1).ker
  let _ : Nonempty I := ⟨o⟩
  have coordinates : ∃ e : H ≃ₗᵢ[ℂ] lp (fun _ : I => (Q-1).ker) 2,
      ∀ i (x : (Q-1).ker), e.symm (lp.single 2 i x) = U i o x := by
    rw [← same]
    exact exists_matrix_unit_decomposition U o starU prodU total
  obtain ⟨e, col⟩ := coordinates
  have mult (i j k : I) (x : H) : U i j (U j k x) = U i k x := by
    exact congrArg (fun A : H →L[ℂ] H => A x) (by simpa using prodU i j j k)
  have row (i : I) (y : H) : ((e y i : K) : H) = U o i y := by
    let z : K := ⟨U o i y, sub_eq_zero.mpr (same ▸ mult o o i y)⟩
    have h : e y i = z := by
      apply ext_inner_left ℂ
      intro k
      calc
        ⟪k, (e y) i⟫_ℂ = ⟪lp.single 2 i k, e y⟫_ℂ := (lp.inner_single_left i k (e y)).symm
        _ = ⟪e.symm (lp.single 2 i k), y⟫_ℂ := (e.symm.inner_map_eq_flip _ y).symm
        _ = ⟪(k : H), U o i y⟫_ℂ := by
          rw [col, ← adjoint_inner_right (U i o), show (U i o).adjoint = U o i from starU i o]
    exact congrArg (fun k : K => k.val) h
  have lifted (T : H →L[ℂ] H) (i j : I) :
      K.subtypeL.comp ((hilbertEntry i j (e.conjStarAlgEquiv T)).comp P) = U o i * T * U j o := by
    apply ContinuousLinearMap.ext
    intro x
    change ((e (T (e.symm (lp.single 2 j (P x)))) i : K) : H) = U o i (T (U j o x))
    rw [col, row, hP, ← same, mult]
  refine ⟨e,col,?_⟩
  apply SetLike.ext
  intro T
  rw [mem_pullVonNeumann, mem_spatialAmplification_iff, mem_iff_matrix_corner_entries M U o mem starU prodU total]
  exact forall_congr' fun i => forall_congr' fun j => by rw [corner, lifted]

end
end InvariantProjections
