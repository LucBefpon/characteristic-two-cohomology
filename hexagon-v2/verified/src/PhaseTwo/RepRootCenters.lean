import PhaseTwo.RepRootError

/-!
# Squares of the middle lines take values in the central coroot direction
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


def middleSpace (d : F.Data) (a : F.P) : Submodule K G.lie :=
  Submodule.span K {w | ∃ b, d.StringCenter a b ∧ F.T.Weight b w}

include g

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem middle_flat : middleSpace d a ≤ d.flatSpace a := by
  apply Submodule.span_le.mpr
  rintro w ⟨b,hb,hw⟩
  exact Submodule.mem_sup_right (perpSpace_mem (hb.signed g) hb.perp hw)

include h

theorem middle_shift_commute (hu : u ∈ middleSpace d a) (ht : t ∈ middleSpace d a) :
    G.model.ad (Sh u) (Sh t) = 0 := by
  have hs (u : G.lie) (t : G.lie) (hu : ∃ b, d.StringCenter a b ∧ F.T.Weight b u)
      (ht : ∃ c, d.StringCenter a c ∧ F.T.Weight c t) : G.model.ad (Sh u) (Sh t) = 0 := by
    obtain ⟨b,hb,hw⟩ := hu
    obtain ⟨c,hc,hw'⟩ := ht
    exact g.outside ((g.shifted_weight h hb hw).ad (g.shifted_weight h hc hw'))
      (by rw [add_pair,sub_pair,sub_pair,hb.perp,hc.perp,g.two];decide)
  let N (u : G.lie) := ((G.model.ad (Sh u)).comp Sh).ker
  have hl (w : G.lie) (hw : ∃ b, d.StringCenter a b ∧ F.T.Weight b w) :
      middleSpace d a ≤ N w := Submodule.span_le.mpr (fun t ht => hs w t hw ht)
  have hk : middleSpace d a ≤ N t := by
    apply Submodule.span_le.mpr
    intro w hw
    change G.model.ad (Sh t) (Sh w) = 0
    rw [G.model.ad_symm]
    exact hl w hw ht
  rw [G.model.ad_symm]
  exact hk hu

theorem middle_shift_square (hu : u ∈ middleSpace d a) : G.rsq (Sh u) = 0 := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b,hb,hv⟩ := hw
    have s : d.Slice a b w := ⟨hv,hb.perp,Or.inl (hb.signed g)⟩
    rw [g.slice_square h s,h.signed_square (hb.signed g) hv,map_zero]
  | zero => rw [map_zero,G.local_rsq_zero]
  | add x y hx hy ihx ihy =>
    rw [map_add,lie_square_sum,ihx,ihy,middle_shift_commute g h hx hy,zero_add,zero_add]
  | smul k w _ ih => rw [map_smul,lie_square_smul,ih,smul_zero]

theorem middle_of_shift (hu : u ∈ d.flatSpace a) :
    G.model.ad Eₐ (Sh u) ∈ middleSpace d a := by
  apply (show d.flatSpace a ≤ (middleSpace d a).comap ((G.model.ad Eₐ).comp Sh) from ?_) hu
  apply flat_le
  intro b w s
  change G.model.ad Eₐ (Sh w) ∈ middleSpace d a
  by_cases hc : d.StringCenter a b
  · have hw := (αr).plus.vector_weight.ad (g.shifted_weight h hc s.weight)
    rw [add_sub_cancel] at hw
    exact Submodule.subset_span ⟨b,hc,hw⟩
  rw [g.unchanged h hc s.weight,G.model.ad_symm,g.slice_upper s hc]
  exact Submodule.zero_mem _

include ht red in
theorem middle_square (hu : u ∈ middleSpace d a) :
    G.rsq u ∈ K ∙ Hₐ := by
  apply g.shifted_image h (flat_square_closed g h ht red (middle_flat g hu))
  have hm := g.flat_square h (middle_flat g hu)
  rwa [middle_shift_square g h hu,zero_sub,Submodule.neg_mem_iff] at hm


end PhaseTwo.Rep
