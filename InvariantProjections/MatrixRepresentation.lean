import InvariantProjections.SignedTower

namespace InvariantProjections
open IspMinimal

/-- A family of local matrix representations respecting the exact CAR inclusions. -/
structure MatrixRepresentation (B : Tolerance) (A : Type*) [CStarAlgebra A] where
  map : ∀ n, ((B.level n).K →L[ℂ] (B.level n).K) →⋆ₐ[ℂ] A
  compatible : ∀ n (x : (B.level n).K →L[ℂ] (B.level n).K),
    map (n + 1) (lift (B.step n (B.level n)).d x) = map n x

end InvariantProjections
