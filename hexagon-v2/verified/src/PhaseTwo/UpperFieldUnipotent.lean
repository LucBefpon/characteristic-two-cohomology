import PhaseTwo.UpperFieldBorel
import CharTwo.VertexUpperRadical
import CharTwo.VertexFixedVectors
import CharTwo.LocalCentralSolvable

/-!
# Intrinsic geometric maximal unipotence

Closed smooth connected subgroups are tested for unipotence on all
finite rational representations. Inclusions and maximality are on
every test algebra. No choice of Borel occurs in these definitions.
-/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}

structure SmoothUnipotent (v : H.Hom G) : Prop where
  closed : v.ClosedImmersion
  smooth : H.Smooth
  connected : H.SchemeConnected
  fixed : H.FixedVectors

def Inside (v : H.Hom G) (f : D.Hom G) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S], (v.point (R := S)).range ≤ (f.point (R := S)).range

structure MaximalUnipotent (v : H.Hom G) : Prop extends SmoothUnipotent v where
  maximal : ∀ {C : Type} [CommRing C] [Algebra K C] (D : AffineGroup K C) (f : D.Hom G),
    SmoothUnipotent f → Inside v f → Inside f v

theorem inside_of_image (hv : v.ClosedImmersion) (s : H.separating)
    (hf : f.ClosedImmersion) (t : D.separating)
    (h : (v.point (R := K)).range ≤ (f.point (R := K)).range) : Inside v f := by
  intro S _ _
  rw [hv.image_hull s,hf.image_hull t]
  intro x hx
  rw [Hull.points] at hx ⊢
  exact fun _ ha => hx _ (fun b hb => ha b (h hb))

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    {U : Subgroup (G.Point K)}

theorem unipotent_solvable (h : G.Unipotent U) : Group.IsSolvable U := by
  obtain ⟨n,hn⟩ := Vertex.unipotent_exponent G
  obtain ⟨W,π,hW,_,hi⟩ := G.finite_faithful
  apply Symbol.central_power_solvable (π := π.comp U.subtype) (k := n)
    (hi.comp Subtype.val_injective)
  intro g
  have he : g^(2^n : ℕ) = 1 := Subtype.ext (hn g.val (h g.val g.property))
  rw [he]
  exact (Subgroup.center _).one_mem

theorem SmoothUnipotent.sep (h : SmoothUnipotent v) : H.separating := by
  let := h.closed.finite_type
  exact H.separating_of_smooth h.smooth

include red in
theorem SmoothUnipotent.ground (h : SmoothUnipotent v) : G.Unipotent (v.point (R := K)).range :=
  (h.closed.fixed_iff_ground (G.separating_of_smooth red.smooth) h.sep).mp h.fixed

include red in
theorem SmoothUnipotent.in_flag (h : SmoothUnipotent v) :
    ∃ F : G.Flag, ((v.point (R := K)).range : Set (G.Point K)) ⊆ F.U := by
  let := red.domain
  let := h.closed.finite_type
  have hu := h.ground red
  have hs : G.SolvableConnected (v.point (R := K)).range :=
    ⟨h.closed.image_closed,v.image_connected (h.connected.geometric h.smooth K),
      unipotent_solvable hu⟩
  obtain ⟨P,hp,hv⟩ := hs.in_borel
  obtain ⟨F,rfl⟩ := borel_flag red hp
  exact ⟨F,fun x hx => ⟨hv hx,hu x hx⟩⟩

end PhaseTwo.UpperField
