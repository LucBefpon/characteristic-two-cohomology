import EveSpinParity
import EveSpinOrientation

/-! Specialize to the released vector family on its own flag, to the direct
model, and to the exceptional low-dimensional presentations. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
open _root_.PhaseTwo.DerivedCover
attribute [local instance] Direct.finite Sp.finite tensor_finiteType
variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem vector_wedge (M : Orthogonal.Vector d n alt) (hl : 1 ≤ r) (hr : r ≤ n)
    (he : alt = true → Even r) :
    ∃ (g : G.Point K) (w : J.P ≃ₗ[ℤ] J.P),
      Swaps r (toMatrix ((projection M.red M.family).point g)) ∧
      g⁻¹ = g ∧ J.Implements g w.toLinearMap ∧ WeylInvolution d w ∧
      w.toLinearMap ∈ d.reflections ∧ Prefix M.c.u r w ∧
      WedgeCell (projection M.red M.family) M.red J g w r true ∧
      RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
        (SchemeKernel.equations (projection M.red M.family)).ideal ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (x : G.Point S),
        x ∈ Translation.minus (projection M.red M.family) J w S ↔
          ∃! v : Sˣ, v^2 = 1 ∧ M.spinAxis v = x := by
  obtain ⟨g,w,hg,hi,hw,hd,hw',hs,hk⟩ := vector_result M hl hr he
  exact ⟨g,w,hg,hi,hw,hd,hw',hs,(vector_slots M).wedge_cell M.red
    (vector_cover M).isogeny hl hr he (vector_axes M) (vector_based M) hg hw hi,hk⟩

theorem released_wedge {red : G.Reductive} {V : Small.Family G n alt}
    {a : Axis (projection red V)} (q : Matched red V a)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    ∃ E : Identification a, SignedWedge E red r ∧ ReferenceImage E red r ∧
      ∀ t (x : Null G), project (projection red V) x.val = blocks K alt t (indices n r) →
        Small.preimageIdeal red V r = RingHom.ker (pull red x).toRingHom := by
  obtain ⟨E,_,hI,_⟩ := released q hl hr he
  have hπ := q.vector.cover.isogeny
  exact ⟨E,signed_wedge E red hπ hl hr he,hI,fun t x hx =>
    (q.exact_ideal r).symm.trans (reference_ideal E red hπ hl hr he hI t x hx)⟩

variable (K)

theorem direct_wedge (hn : 0 < n) (hd : alt = true → 2 ≤ n)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    SignedWedge (Direct.comparison K hn hd) (Direct.isogeny K hn hd).2 r ∧
      ReferenceImage (Direct.comparison K hn hd) (Direct.isogeny K hn hd).2 r :=
  ⟨signed_wedge _ _ (Direct.isogeny K hn hd).1 hl hr he,direct_reference K hn hd hl hr he⟩

theorem dim_three :
    ∃ E : Identification (axis_three K),
      SignedWedge E (Sp.reductive K 1) 1 ∧ ReferenceImage E (Sp.reductive K 1) 1 := by
  obtain ⟨E,h,h',-⟩ := released_wedge (complete_three K) (by decide : 1 ≤ 1) (by decide) (by simp)
  exact ⟨E,h,h'⟩

theorem dim_four :
    (∃ E : Identification (axis_four K),
      SignedWedge E (redFour K) 2 ∧ ReferenceImage E (redFour K) 2) ∧
    (¬ ∃ g, Swaps 1 (toMatrix ((projection (redFour K) (Small.cover₄ K)).point (R := K) g))) ∧
      printed K 2 1 true = 0 := by
  obtain ⟨E,h,h',-⟩ := released_wedge (complete_four K) (by decide : 1 ≤ 2) (by decide)
    (fun _ => ⟨1,rfl⟩)
  refine ⟨⟨E,h,h'⟩,?_,even_singleton K _ (by decide)⟩
  rintro ⟨g,hg⟩
  obtain ⟨k,hk⟩ := swap_parity E (by decide : 1 ≤ 2) hg rfl
  omega

theorem dim_five :
    ∃ E : Identification (axis_five K),
      (∀ r, 1 ≤ r → r ≤ 2 →
        SignedWedge E (Sp.reductive K 2) r ∧ ReferenceImage E (Sp.reductive K 2) r) ∧
      ∃ J d g w c k y, SignedAt E 1 J d g w c k y ∧ ¬ OpenAt J g ∧
        ∀ z, z^2 = 1 → ¬ OpenCell J z g := by
  obtain ⟨E,hE⟩ := AxisImage.five K
  have hp := (complete_five K).vector.cover.isogeny
  refine ⟨E,fun r hl hr => ⟨signed_wedge E _ hp hl hr (by simp),(hE r hl hr).2⟩,?_⟩
  obtain ⟨_,_,_,_,_,_,_,q⟩ := (signed_iff _ _).mp (hE 1 le_rfl (by decide)).1
  obtain ⟨_,_,_,_,_,d',h⟩ := q.bad_flag (Sp.reductive K 2) hp le_rfl (by decide) (by simp)
  exact ⟨_,d',_,_,_,_,_,h⟩

#print axioms vector_wedge
#print axioms released_wedge
#print axioms direct_wedge
#print axioms dim_three
#print axioms dim_four
#print axioms dim_five
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
