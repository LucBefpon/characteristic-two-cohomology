import PhaseTwo.RepLieMotion
import CharTwo.PerpLine
import CharTwo.LocalLeviPlacement

/-!
# Exact toral error of the string-center replacement
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {u t : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (red : G.Reductive)
local notation "αr" => p.root a g.root
local notation "Hₐ" => Root.corootTangent (p.root a g.root)
local notation "Eₐ" => Parameter.vector (Root.plus (p.root a g.root))
local notation "Fₐ" => p.vectors a
local notation "Sh" => g.shifted h


include g h ht red

theorem flat_square_closed (hu : u ∈ d.flatSpace a) : G.rsq u ∈ d.flatSpace a := by
  obtain ⟨L,_⟩ := g.levi_input h ht red
  rw [← L.tangent_range h ht] at hu ⊢
  obtain ⟨v,rfl⟩ := hu
  exact ⟨_,L.i.tangent_sq v⟩

theorem flat_ad_closed (hu : u ∈ d.flatSpace a) (hv : t ∈ d.flatSpace a) :
    G.model.ad u t ∈ d.flatSpace a := by
  have hm := (d.flatSpace a).sub_mem (flat_square_closed g h ht red
    ((d.flatSpace a).add_mem hu hv)) ((d.flatSpace a).add_mem (flat_square_closed g h ht red hu)
      (flat_square_closed g h ht red hv))
  rwa [lie_square_sum,add_sub_cancel_left] at hm

omit ht red in
theorem shift_toral (hu : u ∈ K ∙ Hₐ) : Sh u = u := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [map_smul,g.shifted_coroot h]

theorem shift_center_error (s : d.Slice a b u) (r : d.Slice a c t)
    (hb : d.StringCenter a b) (hc : d.StringCenter a c) :
    G.model.ad (Sh u) (Sh t) - Sh (G.model.ad u t) ∈ K ∙ Hₐ := by
  have he := g.outside ((g.shifted_weight h hb s.weight).ad (g.shifted_weight h hc r.weight))
    (by rw [add_pair,sub_pair,sub_pair,s.perp,r.perp,g.two];decide)
  have hm := g.center_bracket h s r hb hc
  rw [he,zero_sub,Submodule.neg_mem_iff] at hm
  have hn := g.shifted_image h (flat_ad_closed g h ht red s.mem r.mem) hm
  rw [he,zero_sub,shift_toral g h hn]
  exact Submodule.neg_mem _ hn

theorem shift_slice_error (s : d.Slice a b u) (r : d.Slice a c t) :
    G.model.ad (Sh u) (Sh t) - Sh (G.model.ad u t) ∈ K ∙ Hₐ := by
  by_cases hb : d.StringCenter a b
  · by_cases hc : d.StringCenter a c
    · exact shift_center_error g h ht red s r hb hc
    rw [G.model.ad_symm,G.model.ad_symm u t,g.mixed_bracket h r s hc hb,sub_self]
    exact Submodule.zero_mem _
  by_cases hc : d.StringCenter a c
  · rw [g.mixed_bracket h s r hb hc,sub_self]
    exact Submodule.zero_mem _
  have hn : ¬d.StringCenter a (b+c) := by
    intro he
    rcases s.source with hs|⟨rfl,_⟩
    · rcases r.source with ht'|⟨rfl,_⟩
      · rcases he.components g hs ht' s.perp r.perp with h'|h'
        · exact hb h'.1
        exact hc h'.2
      exact hb (by rwa [add_zero] at he)
    exact hc (by rwa [zero_add] at he)
  rw [g.unchanged h hb s.weight,g.unchanged h hc r.weight,
    g.unchanged h hn (s.weight.ad r.weight),sub_self]
  exact Submodule.zero_mem _


end PhaseTwo.Rep
