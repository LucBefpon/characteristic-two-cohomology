import CharTwo.CartanChart

/-! # Density with each positive root parameter occurring exactly once -/
namespace CharTwo.AffineGroup.Flag.Data.RootGroups
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [Infinite K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (p : d.RootGroups)

def upperLinear (c : ↥d.roots → K) : G.lie :=
  ∑ i : d.roots, c i • (p.root _ i.property).plus.vector

theorem upper_curve_list (c : ↥d.roots → K) (l : List ↥d.roots) :
    HasVelocity (fun t => p.factors l (fun i => c i*t))
      (l.map fun i => c i • (p.root _ i.property).plus.vector).sum := by
  induction l with
  | nil => exact HasVelocity.one G
  | cons i l ih => exact (HasVelocity.parameter _ _).mul ih

theorem upper_curve (c : ↥d.roots → K) :
    HasVelocity (fun t => p.upperWord (fun i => c i*t)) (p.upperLinear c) := by
  have he := p.upper_curve_list c Finset.univ.toList
  rwa [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at he

theorem upperLinear_zero : p.upperLinear 0 = 0 := by
  simp [upperLinear]

theorem upperLinear_add (c c' : ↥d.roots → K) :
    p.upperLinear (c+c') = p.upperLinear c + p.upperLinear c' := by
  simp only [upperLinear,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem upperLinear_single (i : d.roots) (k : K) :
    p.upperLinear (fun j => if j = i then k else 0) = k • (p.root _ i.property).plus.vector := by
  rw [upperLinear,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),ite_eq_left rfl]
  intro j _ hn
  rw [ite_eq_right hn,zero_smul]

namespace RootSpaces
variable {p} [Algebra.FiniteType K A] (h : p.RootSpaces) (hc : F.T.SelfCentralizing)
include h

def wordDirections (h : p.RootSpaces) : AddSubmonoid G.lie where
  carrier := {v | ∃ (c : ↥d.roots → K) (y z : G.lie), Along (F.T.τ.range : Set (G.Point K)) y ∧
    Along F.Uminus z ∧ p.upperLinear c+y+z = v}
  zero_mem' := ⟨0,0,0,Along.zero F.T.τ.range.one_mem,Along.zero (unipotents_one F.minus),
    by rw [upperLinear_zero,zero_add,zero_add]⟩
  add_mem' := by
    rintro _ _ ⟨c,y,z,hy,hz,rfl⟩ ⟨c',y',z',hy',hz',rfl⟩
    refine ⟨c+c',_,_,hy.add hy' (fun _ hu _ hv => F.T.τ.range.mul_mem hu hv),
      hz.add hz' h.lower_mul,?_⟩
    rw [upperLinear_add,add_add_add_comm (p.upperLinear c) (p.upperLinear c') y y',
      add_add_add_comm]

include hc

theorem weight_word {i : F.P} {v : G.lie} (hw : F.T.Weight i v) (hv : v ≠ 0) :
    v ∈ h.wordDirections := by
  by_cases hi : i = 0
  · subst i
    exact ⟨0,v,0,⟨_,F.T.line_velocity (hc _ hw),fun _ => ⟨_,rfl⟩⟩,
      Along.zero (unipotents_one F.minus),by rw [upperLinear_zero,zero_add,add_zero]⟩
  rcases h.support i hi v hv hw with hp|hm
  · obtain ⟨k,rfl⟩ := h.plus i hp v hw
    exact ⟨(fun j => if j = (⟨i,hp⟩ : d.roots) then k else 0),0,0,
      Along.zero F.T.τ.range.one_mem,Along.zero (unipotents_one F.minus),
      by rw [upperLinear_single,add_zero,add_zero]⟩
  · obtain ⟨c,rfl⟩ := h.minus (-i) hm v (by rwa [neg_neg])
    exact ⟨0,0,_,Along.zero F.T.τ.range.one_mem,
      ⟨_,HasVelocity.parameter (p.root (-i) hm).minus c,fun t => (p.root (-i) hm).negative _⟩,
      by rw [upperLinear_zero,zero_add,zero_add]⟩

theorem all_word :
    G.AllDirections {g | ∃ (z : ↥d.roots → K), ∃ t ∈ F.T.τ.range, ∃ v ∈ F.Uminus,
      p.upperWord z * t * v = g} := by
  intro v
  obtain ⟨S,w,hw,he⟩ := F.T.ad_expansion v
  have hm : v ∈ h.wordDirections := by
    rw [← he]
    exact h.wordDirections.sum_mem (fun i hi => h.weight_word hc (hw i hi).1 (hw i hi).2)
  obtain ⟨c,y,z,⟨_,hy,hg⟩,⟨_,hz,hk⟩,rfl⟩ := hm
  exact ⟨_,((p.upper_curve c).mul hy).mul hz,fun t =>
    ⟨fun i => c i*t,_,hg t,_,hk t,rfl⟩⟩

variable [IsDomain A]

theorem chart_detect {i : F.P} {x : A} (hx : x ∈ d.inducedSpace i)
    (hz : p.upperChart x = 0) : x = 0 := by
  apply (h.all_word hc).dense
  rintro _ ⟨z,t,ht,v,hv,rfl⟩
  have he := d.mem_inducedSpace.mp hx
  have hv' := he.2.1 (p.upperWord z*t) v⁻¹ (unipotents_inv hv)
  have ht' := he.2.2 (p.upperWord z) t⁻¹ (F.T.τ.range.inv_mem ht)
  rw [inv_inv] at hv' ht'
  rw [← G.regular_apply,hv',ht',← upperChart_at,hz,map_zero,mul_zero]

theorem chart_injective {i : F.P} {x y : A} (hx : x ∈ d.inducedSpace i)
    (hy : y ∈ d.inducedSpace i) (he : p.upperChart x = p.upperChart y) : x = y := by
  apply sub_eq_zero.mp
  exact h.chart_detect hc ((d.inducedSpace i).sub_mem hx hy) (by rw [map_sub,he,sub_self])

end RootSpaces
end
end CharTwo.AffineGroup.Flag.Data.RootGroups
