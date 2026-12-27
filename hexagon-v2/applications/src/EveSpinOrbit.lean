import EveSpinMatch
import TFBridgeReference

/-! Statement on one flag and one lift, using the released open tests
and the released rank-ideal equation. -/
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
open CharTwo.AstraSprint.Orbit CharTwo.Vertex
open _root_.PhaseTwo.DerivedCover
variable [IsAlgClosed K] [Algebra.FiniteType K A]
  {u : Fin n → J.P} {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}

theorem lift_blocks (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (t : Bool) :
    ∃! x : Null G, project π x.val = blocks K alt t (indices n r) := by
  obtain ⟨hn,hd⟩ := ambient_bounds hl hr he
  obtain ⟨ha,hb,-⟩ := SO.conjugate_mem (reference_blocks K hl hr he t) (SO.ref_mem _ _ _ _)
  exact lift_null red hπ hn hd ha hb

theorem lift_reference (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    ∃! x : Null G, project π x.val = SO.reference alt n r K := by
  obtain ⟨hn,hd⟩ := ambient_bounds hl hr he
  exact lift_null red hπ hn hd (SO.ref_mem _ _ _ _).1 (SO.ref_mem _ _ _ _).2.1

theorem orbit_kernel (red : G.Reductive) {x y : Null G} {z : G.Point K} (he : tr x z = y) :
    RingHom.ker (pull red x).toRingHom = RingHom.ker (pull red y).toRingHom := by
  have aux (v q : Null G) (b : G.Point K) (hb : tr v b = q) :
      RingHom.ker (pull red v).toRingHom ≤ RingHom.ker (pull red q).toRingHom := by
    intro f hf
    change pull red v f = 0 at hf
    change pull red q f = 0
    apply G.separating_of_smooth red.smooth
    intro c
    have eq : tr q c = tr v (c*b) := by
      rw [← hb]
      exact Subtype.ext (localAd_mul c b v.val).symm
    rw [pull_apply,eq,← pull_apply red,hf,map_zero,map_zero]
  apply le_antisymm (aux _ _ _ he)
  refine aux _ _ z⁻¹ ?_
  rw [← he]
  apply Subtype.ext
  change localAd z⁻¹ (localAd z x.val) = x.val
  rw [← localAd_mul,inv_mul_cancel,localAd_one]

/-- Transport the ideal equation only when it is supplied by the separate
reference theorem. The cell and match arguments do not depend on this. -/
theorem reference_ideal {a : Axis π} (E : Identification a) (red : G.Reductive)
    (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r)
    (hI : ReferenceImage E red r) (t : Bool) (x : Null G)
    (hx : project π x.val = blocks K alt t (indices n r)) :
    Ideal.map π.pullN (rankIdeal K n r alt) = RingHom.ker (pull red x).toRingHom := by
  obtain ⟨y,hy,hy',-⟩ := hI
  rw [project_cone] at hy
  obtain ⟨_,hz,-⟩ := lift_reference_blocks red hπ hl hr he t hy hx
  exact hy'.trans (orbit_kernel red hz)

/-- The actual open-cell tests at one fixed label. -/
structure LabelAt (red : G.Reductive) (J : G.Flag) (g : G.Point K)
    (w : J.P ≃ₗ[ℤ] J.P) (x : Null G) : Prop where
  orbit : IsConj (expPoint red x).val g
  cell : OpenCell J (expPoint red x).val g
  unique : ∀ (z : G.Point K) (v : J.P ≃ₗ[ℤ] J.P), J.Implements z v.toLinearMap →
    OpenCell J (expPoint red x).val z → w = v

/-- All fields concern the same flag, signed lift and lattice map. The class
statements include both orientations. Openness at a specific representative
is asserted for the orientation aligned with the positive roots. -/
structure WedgeCell (π : G.Hom (special K n alt)) (red : G.Reductive)
    (J : G.Flag) (g : G.Point K) (w : J.P ≃ₗ[ℤ] J.P) (r : ℕ) (o : Bool) : Prop where
  atLift : OpenAt J g
  lifts : ∀ t, ∃! x : Null G, project π x.val = blocks K alt t (indices n r)
  ordered : ∀ x : Null G, project π x.val = blocks K alt o (indices n r) →
    OpenAt J (expPoint red x).val ∧
    (∃ (hg : g^2 = 1), ∃ b ∈ J.plus ⊓ moving_group J g,
      tr x b = psiPoint red ⟨g,hg⟩ ∧ b * (expPoint red x).val * b⁻¹ = g) ∧
    ∃ a : CharTwo.AstraSprint.Orbit.Coord x.property, a ≠ 0 ∧ ∀ p : CharTwo.AstraSprint.Orbit.Coord x.property →ₐ[K] K, p a ≠ 0 →
      ∃ b ∈ J.plus, p = b.eval.comp ((closureAction red.smooth x.property).orbitAt
        (atRep x.property))
  printedCell : ∀ x : Null G, project π x.val = printed K n r alt → LabelAt red J g w x
  referenceCell : ∀ y : Null G, project π y.val = SO.reference alt n r K → LabelAt red J g w y
  reversal : ∀ x z : Null G, project π x.val = printed K n r alt →
    project π z.val = blocks K alt true (indices n r) →
    tr x g = z ∧ g * (expPoint red x).val * g⁻¹ = (expPoint red z).val

theorem Slots.wedge_cell (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hb : Based alt d u) (hg : Swaps r (toMatrix (π.point g)))
    (hw : J.Implements g w.toLinearMap) (hi : g⁻¹ = g) :
    WedgeCell π red J g w r o := by
  have hs := h.signs hg hw
  have ho := h.open_at red hπ h₂ hb hs hw hi
  have make (x : Null G) (hc : IsConj (expPoint red x).val g) : LabelAt red J g w x :=
    ⟨hc,cell_of_conj ho hc,fun _ _ hv => open_cell_unique red d hw hv (cell_of_conj ho hc)⟩
  have printed' (x : Null G) (hx : project π x.val = printed K n r alt) :=
    h.class_conjugate red hπ hl hr he h₂ hg hw hi x false hx
  refine ⟨ho,lift_blocks red hπ hl hr he,?_,fun x hx => make x (printed' x hx),?_,
    fun _ _ hx hz => swap_lift red hπ hg (o := false) hx hz⟩
  · intro x hx
    obtain ⟨b,hb',ht,hb''⟩ := h.matched red hπ hl hr he h₂ hb hs hw hi x hx
    have hox := open_translate hb'.1 hb'' ho
    exact ⟨hox,⟨_,b,hb',ht,hb''⟩,cone_open red x hox⟩
  intro y hy
  obtain ⟨x,hx,-⟩ := lift_blocks red hπ hl hr he false
  obtain ⟨b,_,he'⟩ := lift_reference_blocks red hπ hl hr he false hy hx
  exact make y ((isConj_iff.mpr ⟨b,he'⟩).trans (printed' x hx))

#print axioms lift_blocks
#print axioms lift_reference
#print axioms orbit_kernel
#print axioms reference_ideal
#print axioms Slots.wedge_cell
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
