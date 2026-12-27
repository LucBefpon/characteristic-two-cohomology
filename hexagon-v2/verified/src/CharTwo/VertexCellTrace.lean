import CharTwo.VertexCellPaths

/-!
# The full positive product on the chart

Moving a root translation through a word of derivatives introduces
only strictly higher-weight corrections. These vanish when the total
weight reaches the sum of all positive heights.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data.RootGroups

open CharTwo.AffineGroup.Cartier Vertex Vertex.Positive Vertex.FRegular MvPolynomial
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {r : d.RootGroups}
    {l : List ↥d.roots} {x : A} {a : F.P} {v : G.lie}

theorem P_snoc (r : d.RootGroups) (l : List ↥d.roots) (i : d.roots) (x : A) :
    r.P (l++[i]) x = r.P l (r.E i x) := by
  rw [P,P,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,mul_apply_eq_comp]

omit [CharP K 2] [IsAlgClosed K] in
theorem wt_snoc (l : List ↥d.roots) (i : d.roots) :
    wt hgt (l++[i]) = wt hgt l + hgt i := by
  rw [wt_append,wt_cons,show wt hgt ([] : List ↥d.roots) = 0 from rfl,add_zero]

def Bound (r : d.RootGroups) (x : A) (n : ℤ) : Prop :=
  ∀ l : List ↥d.roots, n < wt hgt l → r.P l x = 0

theorem Bound.step {n : ℤ} {i : d.roots} (hx : r.Bound x (n+hgt i)) {j : d.roots}
    (hj : hgt i ≤ hgt j) : r.Bound (r.E j x) n := by
  intro l hl
  rw [← P_snoc]
  apply hx
  rw [wt_snoc]
  omega

theorem E_pass (r : d.RootGroups) (i : d.roots) (q : F.Parameter a) (t : K) (x : A) :
    r.E i (G.regularR (q.u t) x) =
      G.regularR (q.u t) (field G (localAd (q.u t) (r.rootE i)) x) := by
  rw [CharTwo.AffineGroup.Cartier.conjugate,← localAd_mul,← q.add,CharTwo.add_self_eq_zero,
    q.zero,localAd_one]
  rfl

namespace RootSpaces
variable [Algebra.FiniteType K A] (h : r.RootSpaces)
include h

theorem pass (q : F.Parameter a) (ha : 0 < d.height a) (t : K)
    (l : List ↥d.roots) (hx : r.Bound x (wt hgt l)) :
    r.P l (G.regularR (q.u t) x) = G.regularR (q.u t) (r.P l x) := by
  induction l using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton l i ih =>
    rw [wt_snoc] at hx
    obtain ⟨N,hN,he⟩ := q.expansion (r.rootE i)
    rw [P_snoc,P_snoc,r.E_pass,he,map_sum,LinearMap.sum_apply,map_sum,map_sum]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega : 0 < N))]
    · rw [pow_zero,one_smul,q.term_zero]
      exact ih (hx.step le_rfl)
    intro m _ hm
    have hw := q.term_weight (r.E_weight i) m
    by_cases hz : q.term (r.rootE i) m = 0
    · rw [hz,smul_zero,map_zero,LinearMap.zero_apply,map_zero,map_zero]
    have ht : hgt i < d.height (i.val+(m:ℤ) • a) := by
      change d.linearHeight i.val < d.linearHeight _
      rw [map_add,map_zsmul,smul_eq_mul]
      exact lt_add_of_pos_right _ (mul_pos (by omega) ha)
    obtain ⟨j,c,hj,hj'⟩ := h.positive_vector hw hz ((h.relations.pos i).trans ht)
    have hgt' : hgt i < hgt j := by rw [hgt,hgt,hj];exact ht
    have hv := hx (l++[j]) (by rw [wt_snoc];omega)
    rw [P_snoc] at hv
    rw [hj',smul_smul,map_smul,LinearMap.smul_apply,map_smul,map_smul]
    change _ • r.P l (G.regularR (q.u t) (r.E j x)) = 0
    rw [ih (hx.step hgt'.le),hv,map_zero,smul_zero]

theorem move (w : ↥d.roots → K) (x : A) (l m : List ↥d.roots)
    (hw : ∑ i : d.roots, hgt i ≤ wt hgt (l++m)) :
    r.P l (r.shifted w m x) = G.regularR (r.factors m w) (r.P (l++m) x) := by
  induction m generalizing l with
  | nil =>
    rw [List.append_nil,factors,List.map_nil,List.prod_nil,map_one,one_apply_eq_self]
    rfl
  | cons i m ih =>
    have hb : r.Bound (r.E i (r.shifted w m x)) (wt hgt l) := by
      intro l' hl'
      have hgt' : ∑ j : d.roots, hgt j < wt hgt ((l'++[i])++m) := by
        rw [wt_append,wt_snoc]
        rw [wt_append,wt_cons] at hw
        omega
      rw [← P_snoc,ih _ hgt'.le]
      have hz : r.P ((l'++[i])++m) = 0 := h.relations.overweight _ hgt'
      rw [hz,LinearMap.zero_apply,map_zero]
    have hw' : ∑ j : d.roots, hgt j ≤ wt hgt ((l++[i])++m) := by
      rw [List.append_assoc,List.singleton_append]
      exact hw
    change r.P l (G.regularR (r.coord w i) (r.E i (r.shifted w m x))) =
      G.regularR (r.coord w i * r.factors m w) _
    rw [coord,h.pass _ (h.support.positive _ i.property) _ _ hb,← P_snoc,ih _ hw',
      List.append_assoc,List.singleton_append,map_mul,mul_apply_eq_comp]

theorem trace_on_chart (sep : G.separating) (x : A) :
    r.upperChart (r.traceOp x) = cartier K ↥d.roots (r.upperChart x) ^ 2 := by
  apply Polar.polynomial_ext
  intro z
  have hm : r.shifted z Finset.univ.toList x = G.regularR (r.upperWord z) (r.traceOp x) :=
    h.move z x [] Finset.univ.toList (by rw [List.nil_append,wt_list])
  rw [r.shifted_value sep,hm,regular_right,one_mul,r.upperChart_at]

theorem stable (hc : F.T.SelfCentralizing) (sep : G.separating) (s : G.Smooth)
    (hx : x ∈ d.inducedSpace (d.rootSum+(a+a))) :
    ∃ y ∈ d.inducedSpace a, r.upperChart y = cartier K ↥d.roots (r.upperChart x) := by
  obtain ⟨y,hy,he⟩ := h.trace_root hc sep s hx
  refine ⟨y,hy,frobenius_inj _ 2 ?_⟩
  rw [frobenius_def,frobenius_def,← map_pow,he,h.trace_on_chart sep]

end RootSpaces
end CharTwo.AffineGroup.Flag.Data.RootGroups
