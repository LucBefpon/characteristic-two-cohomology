import CharTwo.VertexSocle
import CharTwo.LocalHighestAd

/-!
# The positive restricted operators on the group

The positive infinitesimal root translations have square zero. Their
bracket has the sum of the two weights. This realizes the abstract
operator relations and the cyclic-module kernel computation on the
coordinate ring of the group.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data.RootGroups

open CharTwo.Lattice CharTwo.AffineGroup.Cartier Vertex.Positive
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {x y : A}
    {v : G.lie} {r : d.RootGroups}

abbrev hgt (i : d.roots) : ℤ := d.height i.val

abbrev rootE (r : d.RootGroups) (i : d.roots) : G.lie := (r.root _ i.property).plus.vector

def traceOp (r : d.RootGroups) : Module.End K A := r.P Finset.univ.toList

theorem E_weight (r : d.RootGroups) (i : d.roots) : F.T.Weight i.val (r.rootE i) :=
  Parameter.vector_weight _

theorem P_weight (r : d.RootGroups) (hx : Eigen F a x) (l : List ↥d.roots) :
    Eigen F (a+(l.map Subtype.val).sum) (r.P l x) := by
  induction l with
  | nil => rw [List.map_nil,List.sum_nil,add_zero];exact hx
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,add_comm i.val,← add_assoc]
    exact ih.field_shift (r.E_weight i)

theorem trace_weight (r : d.RootGroups) (hx : Eigen F a x) :
    Eigen F (a+d.rootSum) (r.traceOp x) := by
  have he := r.P_weight hx Finset.univ.toList
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,
    Finset.sum_coe_sort d.roots (fun i => i)] at he
  exact he

theorem RootSpaces.positive_vector (h : r.RootSpaces) (hv : F.T.Weight a v)
    (hn : v ≠ 0) (ha : 0 < d.height a) :
    ∃ (i : d.roots) (c : K), i.val = a ∧ v = c • r.rootE i := by
  have hz : a ≠ 0 := fun he => by rw [he,d.height_zero] at ha; exact lt_irrefl _ ha
  rcases h.support _ hz v hn hv with hp|hm
  · obtain ⟨c,hc⟩ := h.plus _ hp v hv
    exact ⟨⟨_,hp⟩,c,rfl,hc⟩
  have he : d.height (-a) = -d.height a := neg_pair _ _
  have := h.support.positive _ hm
  omega

variable [Algebra.FiniteType K A]

theorem E_square (r : d.RootGroups) (i : d.roots) : r.E i * r.E i = 0 := by
  have he : (r.rootE i).val * (r.rootE i).val = 0 :=
    congrArg Subtype.val (r.root _ i.property).plus.vector_square
  change G.rightRegular.rep.action (r.rootE i).val * G.rightRegular.rep.action (r.rootE i).val = 0
  rw [← map_mul,he,map_zero]

theorem E_commutator (r : d.RootGroups) (i j : d.roots) :
    r.E i * r.E j - r.E j * r.E i = field G (G.model.ad (r.rootE i) (r.rootE j)) := by
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_right (twice K (r.E j * r.E i))]
  exact LinearMap.ext (fun x => (bracket (r.rootE i) (r.rootE j) x).symm)

namespace RootSpaces
variable (h : r.RootSpaces)
include h

theorem relations : Relations K r.E hgt where
  pos i := h.support.positive _ i.property
  square := r.E_square
  exchange i j := by
    rw [E_commutator]
    by_cases hz : G.model.ad (r.rootE i) (r.rootE j) = 0
    · exact Or.inl (by rw [hz,map_zero])
    have hw := (r.E_weight i).ad (r.E_weight j)
    have he := d.height_add i.val j.val
    obtain ⟨k,c,hk,hc⟩ := h.positive_vector hw hz (by
      rw [he]
      exact add_pos (h.support.positive _ i.property) (h.support.positive _ j.property))
    refine Or.inr ⟨k,c,by rw [hgt,hk,he],?_⟩
    rw [hc,map_smul]
    rfl

theorem trace_order {l : List ↥d.roots} (hl : l.Nodup) (hu : l.toFinset = Finset.univ) :
    r.P l = r.traceOp := h.relations.top hl hu

theorem kills_trace (i : d.roots) (x : A) : r.E i (r.traceOp x) = 0 := by
  have he := h.relations.overweight (i::Finset.univ.toList) (by
    rw [wt_cons,wt_list]
    exact lt_add_of_pos_left _ (h.relations.pos i))
  exact LinearMap.congr_fun he x

theorem positive_kills (hv : F.T.Weight a v) (ha : 0 < d.height a) (x : A) :
    field G v (r.traceOp x) = 0 := by
  by_cases hn : v = 0
  · rw [hn,map_zero,LinearMap.zero_apply]
  obtain ⟨i,c,_,he⟩ := h.positive_vector hv hn ha
  rw [he,map_smul,LinearMap.smul_apply]
  exact (congrArg (fun z => c • z) (h.kills_trace i x)).trans (smul_zero _)

theorem socle (hx : r.traceOp x ≠ 0) (hy : y ∈ cyclic r.E x) (hk : ∀ i, r.E i y = 0) :
    ∃ c : K, c • r.traceOp x = y := h.relations.socle hx hy hk

theorem kills_generator (i : d.roots) (x : A) (hx : r.E i x = 0) : r.traceOp x = 0 := by
  let S := (Finset.univ : Finset ↥d.roots).erase i
  have he : word r.E Finset.univ.toList = word r.E S.toList * r.E i := by
    rw [← show word r.E [i] = r.E i from List.prod_singleton,← word_append]
    symm
    apply h.relations.top
    · apply List.nodup_append'.mpr
      exact ⟨S.nodup_toList,by simp,List.disjoint_singleton.mpr
        (fun hi => Finset.notMem_erase i _ (Finset.mem_toList.mp hi))⟩
    rw [List.toFinset_append,Finset.toList_toFinset,Finset.union_comm]
    exact Finset.insert_erase (Finset.mem_univ i)
  change word r.E Finset.univ.toList x = 0
  rw [he,mul_apply_eq_comp,hx,map_zero]

end RootSpaces
end CharTwo.AffineGroup.Flag.Data.RootGroups
