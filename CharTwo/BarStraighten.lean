import CharTwo.BarBasis
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Restricted PBW straightening at an adjacent product

If a concatenation is strictly increasing, its product is the ordered
word itself. Otherwise the product is a linear combination of words
strictly earlier in length-lexicographic order. The proof uses the two
restricted relations and works inside arbitrary left and right contexts.
The result is stated by testing against linear functionals.
-/

namespace CharTwo.Bar.PBW
noncomputable section

variable {K V ι : Type} [Field K] [NonUnitalRing V] [Module K V]
  [IsScalarTower K V V] [SMulCommClass K V V]
  [LinearOrder ι] (v : ι → V)

/-- The two restricted relations, without a choice of structure constants. -/
structure Relations (K : Type) [Field K] {V ι : Type} [NonUnitalRing V] [Module K V]
    (v : ι → V) : Prop where
  square : ∀ i, v i * v i ∈ Submodule.span K (Set.range v)
  bracket : ∀ i j, v i * v j + v j * v i ∈ Submodule.span K (Set.range v)

/-- The restricted PBW input, entirely in the augmentation ideal.
The ordered basis excludes the empty product. -/
structure Presentation (K : Type) [Field K] {V ι : Type} [NonUnitalRing V] [Module K V]
    [LinearOrder ι] (v : ι → V) extends Relations K v where
  basis : Module.Basis (Block ι) K V
  on_basis : ∀ a, basis a = word v a

omit [LinearOrder ι] [IsScalarTower K V V] [SMulCommClass K V V] in
private theorem kills_span (L : V →ₗ[K] K) (h : ∀ i, L (v i) = 0)
    {a : V} (ha : a ∈ Submodule.span K (Set.range v)) : L a = 0 := by
  have he : Submodule.span K (Set.range v) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  exact he ha

omit [IsScalarTower K V V] [SMulCommClass K V V] in
private theorem exchange (r : Relations K v) (L : V →ₗ[K] K) {x y : ι} (h : y ≤ x)
    (hz : ∀ i, L (v i) = 0) (hs : y < x → L (v y * v x) = 0) :
    L (v x * v y) = 0 := by
  rcases h.eq_or_lt with he | hl
  · subst y
    exact kills_span v L hz (r.square x)
  · have he := kills_span v L hz (r.bracket x y)
    rwa [map_add, hs hl, add_zero] at he

omit [LinearOrder ι] in
def surround (K : Type) [Field K] {V ι : Type} [NonUnitalRing V] [Module K V]
    [IsScalarTower K V V] [SMulCommClass K V V] (v : ι → V) (p q : List ι) : V →ₗ[K] V := by
  classical
  exact (if p = [] then LinearMap.id else LinearMap.mulLeft K (mulList v p)).comp
    (if q = [] then LinearMap.id else LinearMap.mulRight K (mulList v q))

omit [LinearOrder ι] in
theorem surround_apply (p q t : List ι) (ht : t ≠ []) :
    surround K v p q (mulList v t) = mulList v (p ++ (t ++ q)) := by
  classical
  unfold surround
  rw [LinearMap.comp_apply]
  have hr : (if q = [] then (LinearMap.id : V →ₗ[K] V) else
      LinearMap.mulRight K (mulList v q)) (mulList v t) = mulList v (t ++ q) := by
    by_cases hq : q = []
    · subst q
      simp
    · rw [ite_eq_right hq, mulList_append v t q ht hq]
      rfl
  rw [hr]
  by_cases hp : p = []
  · subst p
    simp
  · rw [ite_eq_right hp, mulList_append v p (t ++ q) hp (by simp [ht])]
    rfl

private theorem adjacent_failure {l : List ι} (hl : ¬ l.Pairwise (· < ·)) :
    ∃ p x y q, l = p ++ x :: y :: q ∧ y ≤ x := by
  induction l with
  | nil => simp at hl
  | cons x l ih =>
    cases l with
    | nil => simp at hl
    | cons y l =>
      by_cases h : x < y
      · have ht : ¬ (y :: l).Pairwise (· < ·) := by
          intro hy
          apply hl
          rw [List.pairwise_cons]
          refine ⟨?_, hy⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact h
          · exact h.trans ((List.pairwise_cons.mp hy).1 z hz)
        obtain ⟨p, a, b, q, he, hab⟩ := ih ht
        exact ⟨x :: p, a, b, q, by rw [he]; rfl, hab⟩
      · exact ⟨[], x, y, l, rfl, le_of_not_gt h⟩

variable [Fintype ι]

/-- A disordered product is detected only by values earlier in the
length-lexicographic order. -/
theorem lower_product (r : Relations K v) (L : V →ₗ[K] K) (l : List ι)
    (hl : ¬ l.Pairwise (· < ·))
    (h : ∀ a : Block ι, index a.letters < index l → L (word v a) = 0) :
    L (mulList v l) = 0 := by
  induction l using (measure (index (ι := ι))).wf.induction with
  | h l ih =>
    have earlier (t : List ι) (ht : index t < index l) : L (mulList v t) = 0 := by
      by_cases hn : t = []
      · subst t
        rw [mulList, map_zero]
      by_cases hs : t.Pairwise (· < ·)
      · exact h ⟨t, hn, hs⟩ ht
      · exact ih t ht hs (fun a ha => h a (ha.trans ht))
    obtain ⟨p, x, y, q, he, hxy⟩ := adjacent_failure hl
    have hctx (t : List ι) (ht : t ≠ []) (hlt : index t < index [x,y]) :
        L (surround K v p q (mulList v t)) = 0 := by
      rw [surround_apply v p q t ht]
      apply earlier
      rw [he]
      exact index_context hlt p q
    have hswap : L (surround K v p q (v x * v y)) = 0 := by
      apply exchange v r (L.comp (surround K v p q)) hxy
      · intro i
        simpa only [LinearMap.comp_apply, mulList_single] using
          hctx [i] (by simp) (index_shorten x y i)
      · intro hlt
        simpa only [LinearMap.comp_apply, mulList_cons v y [x] (by simp), mulList_single] using
          hctx [y,x] (by simp) (index_swap hlt)
    rw [he]
    have he' := surround_apply (K := K) v p q [x,y] (by simp)
    rw [mulList_cons v x [y] (by simp), mulList_single] at he'
    exact (congrArg L he'.symm).trans hswap

omit [IsScalarTower K V V] [SMulCommClass K V V] in
theorem diagonal_surjective (P : Presentation K v) :
    Function.Surjective (diagonal (K := K) v) := by
  apply diagonal_surjective_of_coords v (fun i => P.basis.coord (Block.single i))
  intro i j
  have hj : v j = P.basis (Block.single j) := by rw [P.on_basis, word_single]
  rw [hj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

end
end CharTwo.Bar.PBW
