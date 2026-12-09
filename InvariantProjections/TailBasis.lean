import Minimal.Limit
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace InvariantProjections.TailBasis
open IspMinimal
open scoped InnerProductSpace

/-- Configurations in the incomplete tensor product based at the reference word. -/
def Word {D : ℕ → Type} (r : ∀ i, D i) :=
  {x : ∀ i, D i // ∃ n, ∀ i ≥ n, x i = r i}

variable {D : ℕ → Type} (r : ∀ i, D i)

abbrev Prefix (D : ℕ → Type) (n : ℕ) := ∀ i : Fin n, D i

/-- Extend a finite word by the reference coordinates at all later sites. -/
def pad (n : ℕ) (w : Prefix D n) : Word r :=
  ⟨fun i => if h : i < n then w ⟨i,h⟩ else r i,
    ⟨n, fun _ hi => dite_eq_right (Nat.not_lt_of_ge hi)⟩⟩

def restrict (n : ℕ) (x : Word r) : Prefix D n := fun i => x.val i

@[simp] theorem restrict_pad (n : ℕ) (w : Prefix D n) : restrict r n (pad r n w) = w := by
  funext i
  simp [restrict,pad,i.isLt]

def append (n : ℕ) (w : Prefix D n) (v : D n) : Prefix D (n+1) :=
  Fin.snoc w v

theorem pad_append (n : ℕ) (w : Prefix D n) :
    pad r (n+1) (append n w (r n)) = pad r n w := by
  apply Subtype.ext
  funext i
  by_cases h : i < n
  · have h' : i < n+1 := by omega
    simp only [pad,dite_eq_left h',dite_eq_left h]
    exact Fin.snoc_castSucc (i := (⟨i,h⟩ : Fin n)) _ _
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt h) with e | e
    · subst i
      simp only [pad,dite_eq_left (Nat.lt_succ_self n),dite_eq_right (Nat.lt_irrefl n)]
      exact Fin.snoc_last _ _
    · simp only [pad,dite_eq_right h,dite_eq_right (show ¬ i < n+1 by omega)]

theorem eventually_pad (x : Word r) : ∃ N, ∀ n ≥ N, pad r n (restrict r n x) = x := by
  obtain ⟨N,hN⟩ := x.property
  refine ⟨N,fun n hn => Subtype.ext (funext fun i => ?_)⟩
  by_cases hi : i < n
  · simp [pad,restrict,hi]
  · exact (dite_eq_right hi).trans (hN i (by omega)).symm

/-- With finite site alphabets the tail class is countable. -/
instance [∀ i, Fintype (D i)] : Countable (Word r) := by
  classical
  let p (w : Σ n, Prefix D n) := pad r w.1 w.2
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨n,hn⟩ := eventually_pad r x
    exact ⟨⟨n,restrict r n x⟩,hn n le_rfl⟩
  exact hp.countable

/-- If every site admits an alternate letter then changing a single site
gives infinitely many distinct vectors of the tail basis. -/
theorem infinite_word (alt : ∀ i, D i) (hne : ∀ i, alt i ≠ r i) : Infinite (Word r) := by
  let mark (n : ℕ) : Word r := ⟨fun i => if i = n then alt i else r i,
    ⟨n+1,fun i hi => ite_eq_right (by omega)⟩⟩
  apply Infinite.of_injective mark
  intro n m h
  by_contra hnm
  have eq := congrArg (fun z : Word r => z.val n) h
  exact hne n (by simpa [mark,hnm] using eq)

/-- A pair word has a finite tail precisely when both component words do. -/
def split {F : ℕ → Type} (s : ∀ i, F i) :
    Word (fun i => (r i,s i)) ≃ Word r × Word s where
  toFun x := (⟨fun i => (x.val i).1, by
    obtain ⟨N,hN⟩ := x.property
    exact ⟨N,fun i hi => congrArg Prod.fst (hN i hi)⟩⟩,
    ⟨fun i => (x.val i).2, by
      obtain ⟨N,hN⟩ := x.property
      exact ⟨N,fun i hi => congrArg Prod.snd (hN i hi)⟩⟩)
  invFun x := ⟨fun i => (x.1.val i,x.2.val i), by
    obtain ⟨m,hm⟩ := x.1.property
    obtain ⟨n,hn⟩ := x.2.property
    exact ⟨max m n, fun i hi => Prod.ext (hm i (le_trans (le_max_left ..) hi))
      (hn i (le_trans (le_max_right ..) hi))⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Realization

variable {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : ∀ n, K n →ₗᵢ[ℂ] K (n+1)} {J : ∀ n, K n →ₗᵢ[ℂ] H}
  [∀ i, Fintype (D i)] (hJ : IsEmbed V J)
  (b : ∀ n, OrthonormalBasis (Prefix D n) ℂ (K n))
  (hb : ∀ n w, b (n+1) (append n w (r n)) = V n (b n w))

include hJ hb in
/-- The Hilbert completion has exactly one basis vector for each finite
change from the reference word. Its coordinates agree with all the finite stages. -/
theorem exists_basis : ∃ u : HilbertBasis (Word r) ℂ H,
    ∀ n w, u (pad r n w) = J n (b n w) := by
  classical
  let f (n : ℕ) (w : Prefix D n) := J n (b n w)
  have move (n m : ℕ) (hm : n ≤ m) (w : Prefix D n) :
      ∃ z : Prefix D m, pad r m z = pad r n w ∧ f m z = f n w := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨w,rfl,rfl⟩
    | succ m hm ih =>
      obtain ⟨z,hz,hf⟩ := ih
      exact ⟨append m z (r m),(pad_append r m z).trans hz,
        (congrArg (J (m+1)) (hb m z)).trans ((hJ.comp m _).trans hf)⟩
  have agree (n m : ℕ) (w : Prefix D n) (z : Prefix D m)
      (e : pad r n w = pad r m z) : f n w = f m z := by
    obtain ⟨a,ha,ha'⟩ := move n (max n m) (le_max_left ..) w
    obtain ⟨c,hc,hc'⟩ := move m (max n m) (le_max_right ..) z
    have eq : a = c := by simpa using congrArg (restrict r (max n m)) (ha.trans (e.trans hc.symm))
    exact ha'.symm.trans ((congrArg (f _) eq).trans hc')
  have cover (x : Word r) : ∃ n, ∃ w : Prefix D n, pad r n w = x := by
    obtain ⟨n,hn⟩ := eventually_pad r x
    exact ⟨n,_,hn n le_rfl⟩
  choose level word hw using cover
  let v (x : Word r) := f (level x) (word x)
  have hv (n : ℕ) (w : Prefix D n) : v (pad r n w) = f n w :=
    agree _ _ _ _ (hw _)
  have orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro x y
    let m := max (level x) (level y)
    obtain ⟨a,ha,ha'⟩ := move _ m (le_max_left ..) (word x)
    obtain ⟨c,hc,hc'⟩ := move _ m (le_max_right ..) (word y)
    have eq : a = c ↔ x = y := by
      constructor
      · intro h
        exact (ha.trans (hw x)).symm.trans ((congrArg (pad r m) h).trans (hc.trans (hw y)))
      · intro h
        simpa using congrArg (restrict r m) ((ha.trans (hw x)).trans (h.trans (hc.trans (hw y)).symm))
    change ⟪f (level x) (word x), f (level y) (word y)⟫_ℂ = _
    rw [← ha',← hc']
    change ⟪J m (b m a),J m (b m c)⟫_ℂ = _
    rw [(J m).inner_map_map,orthonormal_iff_ite.mp (b m).orthonormal,if_congr eq rfl rfl]
  let P := Submodule.span ℂ (Set.range v)
  have mem (n : ℕ) (a : K n) : J n a ∈ P := by
    rw [← (b n).toBasis.sum_repr a,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨_,hv n i⟩
  have dense : ⊤ ≤ P.topologicalClosure := by
    intro x _
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := hJ.dense x (ε/2) (by positivity)
    obtain ⟨a,ha⟩ := hn n le_rfl
    exact ⟨J n a,mem n a,by rw [dist_eq_norm]; linarith⟩
  exact ⟨HilbertBasis.mk orth dense,fun n w => by rw [HilbertBasis.coe_mk]; exact hv n w⟩

end Realization
end InvariantProjections.TailBasis
