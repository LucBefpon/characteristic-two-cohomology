import PhaseTwo.ManuscriptPicardLabelTorus
import CharTwo.SymbolPairConjugacy

/-!
# Corollary 10.3, positive chambers for a prescribed downstairs flag

The image of the upstairs Borel lies in a Borel through the prescribed
torus. Conjugate the latter pair to the chosen one. The conjugation
lifts modulo the center and preserves the torus above it.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Labels

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AstraSprint.Orbit CharTwo.Extension.Integration
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Derived _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 180000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Y : AffineGroup K A} {G : AffineGroup K C} {ρ : Y.Hom (Der G)}
    {F : Y.Flag} {H : G.Flag} {d : H.Data}


structure Aligned (ρ : Y.Hom (Der G)) (F : Y.Flag) (H : G.Flag) : Prop where
  torus : ∀ y : Y.Point K, y ∈ F.T.τ.range ↔ (project ρ).point y ∈ H.T.τ.range
  upper : ∀ y ∈ F.plus, (project ρ).point y ∈ H.plus

theorem containing (red : G.Reductive) (hρ : SchemeCover ρ) (b : Based d ρ)
    (hF : F.T.τ.range = b.T.τ.range) :
    ∃ E : G.Flag, E.T.τ.range = H.T.τ.range ∧
      ∀ y ∈ F.plus, (project ρ).point y ∈ E.plus := by
  let := red.domain
  have hB := hρ.isogeny.push_borel F.positive
  have hs := (Hull.solvable_iff (_root_.commutator (G.Point K)) _).mpr hB.1
  obtain ⟨P,hP,hi⟩ := hs.in_borel
  have hp (y : Y.Point K) (hy : y ∈ F.plus) : (project ρ).point y ∈ P :=
    hi ⟨_,⟨y,hy,rfl⟩,rfl⟩
  obtain ⟨g,hg⟩ := hP.conjugate H.positive
  have ht : H.T.τ.range ≤ P := by
    intro t ht
    obtain ⟨y,hy,z,hz,rfl⟩ := split_torus red hρ b ht
    rw [← hF] at hy
    refine P.mul_mem (hp y (F.torus_plus hy)) ((hg z).mpr ?_)
    rw [Subgroup.mem_center_iff.mp hz g⁻¹,mul_assoc,inv_mul_cancel,mul_one]
    exact H.torus_plus (center_le_torus red H.T H.maximal hz)
  obtain ⟨Q,hQ,he⟩ := H.T.opposite_for_borel red H.maximal hP ht
  exact ⟨⟨_,H.T,H.maximal,P,Q,hP,hQ,he⟩,rfl,hp⟩

theorem flags (red : G.Reductive) (hρ : SchemeCover ρ) (b : Based d ρ) :
    ∃ F : Y.Flag, F.T.τ.range = b.T.τ.range ∧ Aligned ρ F H := by
  let := Y.finite_lie
  obtain ⟨_,hr,_⟩ := b.T.regular_line_exists b.T.local_split
  obtain ⟨P,N,hP,hN,he,_⟩ := inherited_chamber hρ.reductive b.T b.maximal hr
  let D : Y.Flag := ⟨_,b.T,b.maximal,P,N,hP,hN,he⟩
  obtain ⟨E,hE,he'⟩ := containing (F := D) red hρ b rfl
  obtain ⟨g,hg⟩ := Isomorphism.simultaneous red E H
  obtain ⟨a,z,hz,haz⟩ := split red hρ g
  let i := Isomorphism.inner a
  have hc (y : Y.Point K) : (project ρ).point (i.hom.point y) =
      (Isomorphism.inner g).hom.point ((project ρ).point y) := by
    have hv : (project ρ).point a⁻¹ * z⁻¹ = g⁻¹ := by
      rw [map_inv,← haz,mul_inv_rev,Subgroup.mem_center_iff.mp ((Subgroup.center _).inv_mem hz)]
    change (project ρ).point ((conjugate a).point y) =
      (conjugate g).point ((project ρ).point y)
    rw [conjugate_at,conjugate_at]
    simpa only [inv_inv] using project_conj ((Subgroup.center _).inv_mem hz) hv y
  have tor (x : Y.Point K) :
      x ∈ (i.moveFlag D).T.τ.range ↔ (project ρ).point x ∈ H.T.τ.range := by
    rw [← i.hom_point x,i.move_range,hc,← hg.torus,hE]
    exact preimage red hρ b _
  refine ⟨i.moveFlag D,?_,tor,?_⟩
  · exact Subgroup.ext fun y => (tor y).trans (preimage red hρ b y).symm
  intro x hx
  rw [← i.hom_point x,i.move_plus] at hx
  rw [← i.hom_point x,hc,← hg.positive]
  exact he' _ hx


end PhaseTwo.ManuscriptPicard.Labels
