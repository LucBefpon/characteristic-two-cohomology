import RealizationGenerators
import CharTwo.LocalHullOperations
import CharTwo.SymbolBorelTransport

/-! # Density of pinned words

The simple positive directions are nonzero by the bracket calculation.
Conjugation gives the full signed collection of tangent lines. The
characteristic-zero parameter criterion and the big cell give density.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E) (P : Pins E)
open Construction (Node nodeRoot root_induction comm)
open PhaseTwo.ManuscriptPicard.Unipotent.CrossSection

theorem covers_nodes (j : Node E) : ∃ i : Node d, e.wt i.val = j.val := by
  obtain ⟨a,ha⟩ := e.wt.surjective j.val
  have h : a ∈ simpleRoots d.roots := by
    refine mem_simpleRoots.mpr ⟨(e.positive a).mp (ha.symm ▸ nodeRoot j),?_⟩
    intro b hb c hc he
    apply (mem_simpleRoots.mp j.property).2 _ ((e.positive b).mpr hb) _
      ((e.positive c).mpr hc)
    rw [← map_add,he,ha]
  exact ⟨⟨a,h⟩,ha⟩

variable [CharZero L] [IsAlgClosed L] (g : Geometry E)

def direction (J : Subgroup (H.Point L)) (a : D.P) : Prop :=
  ∃ v ∈ subgroupLie J, v ≠ 0 ∧ D.T.Weight a v

include g in
theorem positive_pin {a : D.P} (ha : a ∈ E.roots) (p : Pin E a) :
    Forms.Parameter.vector p.plus ≠ 0 := by
  intro he
  have hz : toral E a = 0 := by
    rw [← pin_bracket g ha p,he]
    apply Subtype.ext
    change (0 : H.Dual)*_ - _*0 = 0
    rw [zero_mul,mul_zero,sub_zero]
  have ht : D.T.dChar a (toral E a) = (Lattice.pair a (E.coroot a) : L) :=
    (D.T.cocharacter_velocity (E.coroot a)).choose_spec.pairing a
  rw [hz,map_zero,(E.reflection _ ha).1,Int.cast_ofNat] at ht
  exact two_ne_zero ht.symm

omit [CharZero L] [IsAlgClosed L] in
theorem reflect_direction (i : Node E) {a : D.P} (ha : direction (D := D) (generated e P) a) :
    direction (D := D) (generated e P) (E.rootReflection i.val a) := by
  obtain ⟨j,hj⟩ := covers_nodes e i
  obtain ⟨x,hx,hn,hw⟩ := ha
  rw [← hj]
  exact ⟨_,subgroupLie_ad hx (rep_mem e P j),
    (localAdEquiv _).map_ne_zero_iff.mpr hn,(pinAt e P j).implements.adjoint hw⟩

include g in
theorem both_directions {a : D.P} (ha : a ∈ E.roots) :
    direction (D := D) (generated e P) a ∧ direction (D := D) (generated e P) (-a) := by
  refine root_induction (P := fun b => direction (D := D) (generated e P) b ∧
    direction (D := D) (generated e P) (-b)) g.support g.reduced ?_ ?_ ha
  · intro i
    obtain ⟨j,hj⟩ := covers_nodes e i
    have h : direction (D := D) (generated e P) i.val := by
      rw [← hj]
      exact ⟨_,parameterIn (pinAt e P j).plus (fun t => letter_mem e P (.pos j t)),
        positive_pin g ((e.positive _).mpr (nodeRoot j)) _,parameterWeight _⟩
    exact ⟨h,(E.reflection_neg _ (nodeRoot i)) ▸ reflect_direction e P i h⟩
  intro i b _ _ h
  have he := (E.reflectionSymmetry _ (nodeRoot i)).square b
  change E.rootReflection i.val (E.rootReflection i.val b) = b at he
  have hp := reflect_direction e P i h.1
  have hm := reflect_direction e P i h.2
  rw [he] at hp
  rw [map_neg,he] at hm
  exact ⟨hp,hm⟩

variable [Algebra.FiniteType L B] [IsDomain B]
include g

theorem parameter_word {a : D.P} (ha : a ∈ E.signedRoots) (p : D.Parameter a) (t : L) :
    p.u t ∈ Hull.closure (generated e P) := by
  have h : direction (D := D) (generated e P) a := by
    rcases (E.mem_signedRoots _).mp ha with hx|hx
    · exact (both_directions e P g hx).1
    simpa only [neg_neg] using (both_directions e P g hx).2
  obtain ⟨v,hv,hn,hw⟩ := h
  have hn' : a ≠ 0 := by
    intro he
    rw [he,E.mem_signedRoots,neg_zero] at ha
    exact ((E.positive _).mp (ha.elim id id)).1 rfl
  obtain ⟨c,hc⟩ := g.rootLine hn' (parameterWeight p) hw hn
  apply parameterInside g.separating p (Hull.closed _)
  rw [Hull.lie,hc]
  exact (subgroupLie _).smul_mem c hv

theorem word_dense {a : B} (h : ∀ w, (word e P w).eval a = 0) : a = 0 := by
  let J := Hull.closure (generated e P)
  have hl : BigCell.lower E ≤ J.toSubmonoid := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨b,hb,p,t,rfl⟩
    exact parameter_word e P g ((E.mem_signedRoots _).mpr (Or.inr (by rwa [neg_neg]))) p t
  have hu : upper E ≤ J.toSubmonoid := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨b,hb,p,t,rfl⟩
    exact parameter_word e P g (g.positive hb) p t
  apply BigCell.dense g
  intro x hx t y hy
  have hm := J.mul_mem (J.mul_mem (hl hx) (Hull.le _ (torus_mem e P ⟨t,rfl⟩))) (hu hy)
  exact hm a (by rintro _ ⟨w,rfl⟩;exact h w)

theorem word_test : Construction.Hopf.Tests (fun w => (word e P w).eval) := by
  intro a b h
  exact sub_eq_zero.mp (word_dense e P g fun w => by rw [map_sub,h w,sub_self])

#print axioms both_directions
#print axioms word_test
end PhaseTwo.Manuscript.Forms.Comparison
