import InvariantProjections.AuxiliaryMatrixUnits

namespace InvariantProjections.MeasuredBasis
open ContinuousLinearMap
open scoped InnerProductSpace Classical
variable {I K : Type*}

theorem wordRow_adjoint_apply (k : K) (x : Coeff I) (i : I) (j : K) :
    (wordRow k).adjoint x (i,j) = if j = k then x i else 0 := by
  have e := adjoint_inner_right (wordRow (I := I) k) (lp.single 2 (i,j) (1 : ℂ)) x
  rw [wordRow_single] at e
  by_cases h : j = k <;> simpa [h,lp.inner_single_left] using e

theorem auxiliaryMatrixUnit_apply (a b : K) (x : Coeff (I × K)) (i : I) (j : K) :
    auxiliaryMatrixUnit a b x (i,j) = if j = a then x (i,b) else 0 :=
  wordRow_adjoint_apply a (wordRow b x) i j

theorem auxiliaryMatrixUnit_mul (a b c d : K) :
    auxiliaryMatrixUnit (I := I) a b * auxiliaryMatrixUnit c d =
      if b = c then auxiliaryMatrixUnit a d else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  ext ⟨i,j⟩
  by_cases h : b = c <;> by_cases hj : j = a <;>
    simp [h,hj,auxiliaryMatrixUnit_apply]

theorem eq_zero_of_auxiliary_diagonals (x : Coeff (I × K))
    (hx : ∀ a, auxiliaryMatrixUnit a a x = 0) : x = 0 := by
  ext ⟨i,j⟩
  have e := congrArg (fun z : Coeff (I × K) => z (i,j)) (hx j)
  simpa [auxiliaryMatrixUnit_apply] using e

theorem auxiliaryMatrixUnit_star (a b : K) :
    star (auxiliaryMatrixUnit (I := I) a b) = auxiliaryMatrixUnit b a := by
  change ((wordRow a).adjoint.comp (wordRow b)).adjoint = _
  simp [auxiliaryMatrixUnit,ContinuousLinearMap.adjoint_comp]

end InvariantProjections.MeasuredBasis
