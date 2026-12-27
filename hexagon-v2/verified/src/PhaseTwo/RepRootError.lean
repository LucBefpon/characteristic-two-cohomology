import PhaseTwo.RepRootFlat

/-!
# The shifted square differs from the original square by a coroot term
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

theorem shift_ad_error (hu : u ∈ d.flatSpace a) (hv : t ∈ d.flatSpace a) :
    G.model.ad (Sh u) (Sh t) - Sh (G.model.ad u t) ∈ K ∙ Hₐ := by
  have ext (u : G.lie) (h₁ : ∀ {b w}, d.Slice a b w →
      G.model.ad (Sh u) (Sh w) - Sh (G.model.ad u w) ∈ K ∙ Hₐ)
      (v : G.lie) (hv : v ∈ d.flatSpace a) :
      G.model.ad (Sh u) (Sh v) - Sh (G.model.ad u v) ∈ K ∙ Hₐ := by
    apply flat_induction hv (fun z => h₁ z)
    · rw [map_zero,map_zero,map_zero,map_zero,sub_self]
      exact Submodule.zero_mem _
    · intro a b ha hb
      rw [map_add,map_add,map_add,map_add,add_sub_add_comm]
      exact Submodule.add_mem _ ha hb
    intro c x hx
    rw [map_smul,map_smul,map_smul,map_smul,← smul_sub]
    exact Submodule.smul_mem _ _ hx
  refine ext u ?_ _ hv
  intro c w sw
  rw [G.model.ad_symm,G.model.ad_symm u w]
  exact ext w (fun z => shift_slice_error g h ht red sw z) _ hu

theorem shift_sq_error (hu : u ∈ d.flatSpace a) :
    G.rsq (Sh u) - Sh (G.rsq u) ∈ K ∙ Hₐ := by
  let P (v : G.lie) := v ∈ d.flatSpace a ∧ G.rsq (Sh v) - Sh (G.rsq v) ∈ K ∙ Hₐ
  suffices P u from this.2
  apply flat_induction (P := P) hu
  · intro b v s
    refine ⟨s.mem,?_⟩
    rw [g.slice_square h s,sub_self]
    exact Submodule.zero_mem _
  · refine ⟨Submodule.zero_mem _,?_⟩
    rw [map_zero,G.local_rsq_zero,map_zero,sub_self]
    exact Submodule.zero_mem _
  · intro a b ha hb
    refine ⟨Submodule.add_mem _ ha.1 hb.1,?_⟩
    rw [map_add,lie_square_sum,lie_square_sum,map_add,map_add,
      add_sub_add_comm,add_sub_add_comm]
    exact Submodule.add_mem _ (Submodule.add_mem _ ha.2 hb.2)
      (shift_ad_error g h ht red ha.1 hb.1)
  intro c w hw
  refine ⟨Submodule.smul_mem _ _ hw.1,?_⟩
  rw [map_smul,lie_square_smul,lie_square_smul,map_smul,← smul_sub]
  exact Submodule.smul_mem _ _ hw.2


end PhaseTwo.Rep
