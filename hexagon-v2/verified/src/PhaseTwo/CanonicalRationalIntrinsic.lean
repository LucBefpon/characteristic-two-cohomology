import PhaseTwo.CanonicalRationalDual
import PhaseTwo.CanonicalDualChange

/-!
# Intrinsic geometric characterization of the full rational action

The geometric criterion on the right does not mention the generator.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {D : ℕ} {p i j : ℤ} {w : Omega U D p}
variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S} {V : IndexedAlgebra L S ℤ} {Y : (G.extendField L).AlgebraAction S}
    {z : Omega V D p} {Z : G.Representation (Omega U D j)}
variable {h : Scalar.Extends K L e} {W : G.Representation (sections U D)}
    {W' : (G.extendField L).Representation (sections V D)}
variable [CharP L 2] [IsNoetherianRing R] (c : Compatible h U V) (J : Internal V)

def Compatible.Matches (hY : Graded V Y) (W : G.Representation (sections U D)) : Prop :=
  ∀ (g : (G.extendField L).Point L) (x : L ⊗[K] sections U D) j,
    c.omegaChange J D j
        ((sectionEval U D j).baseChange L (W.onTest L (G.restrictPoint L L g) x)) =
      hY.omegaAction D j g
        (c.omegaChange J D j ((sectionEval U D j).baseChange L x))

theorem Compatible.matches_iff (sep : (G.extendField L).separating)
    (I : Internal U) (hY : Graded V Y) (hz : Generates (c.omegaUp J w))
    (hg : ∀ g, hY.omegaAction D p g (c.omegaUp J w) = c.omegaUp J w)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) :
    W.Intertwines X.rep ((c.generates_descend J hz).sectionsEquiv I).symm.toLinearMap ↔
      c.Matches J hY W := by
  rw [sections_iff sep h I J hY (c.generates_descend J hz) hz hg he]
  simp only [Compatible.Matches,c.sections_component J I (c.generates_descend J hz) hz]

theorem Compatible.sections_geometric (sep : (G.extendField L).separating)
    (I : Internal U) (hY : Graded V Y) (hz : Generates (c.omegaUp J w))
    (hg : ∀ g, hY.omegaAction D p g (c.omegaUp J w) = c.omegaUp J w)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) :
    ∃! W : G.Representation (sections U D), c.Matches J hY W := by
  have hh := geometric_sections sep h I J hY (c.generates_descend J hz) hz hg he
  simp only [c.sections_component J I (c.generates_descend J hz) hz] at hh
  exact hh


theorem Compatible.matches (I : Internal U) (hY : Graded V Y)
    (hz : Generates (c.omegaUp J w))
    (hg : ∀ g, hY.omegaAction D p g (c.omegaUp J w) = c.omegaUp J w)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (hW : W.Intertwines X.rep ((c.generates_descend J hz).sectionsEquiv I).symm.toLinearMap) :
    c.Matches J hY W := by
  intro g x j
  have hw := c.generates_descend J hz
  have hh := (Representation.intertwines_test _ _ _).mp hW L (G.restrictPoint L L g) x
  rw [← c.sections_component J I hw hz,← c.sections_component J I hw hz,
    sectionsChange_apply,← hh,ring_actionChange h he,hz.section_action J hY hg,
    sectionsChange_apply]

theorem Compatible.omega_action (hY : Graded V Y) (hz : Generates (c.omegaUp J w))
    (hg : ∀ g, hY.omegaAction D p g (c.omegaUp J w) = c.omegaUp J w)
    (a : i+p = j) (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (hZ : Z.Intertwines X.rep (decode (c.generates_descend J hz) a))
    (g : (G.extendField L).Point L) (x : L ⊗[K] Omega U D j) :
    c.omegaChange J D j (Z.onTest L (G.restrictPoint L L g) x) =
      hY.omegaAction D j g (c.omegaChange J D j x) :=
  geometric_action h hY (c.generates_descend J hz) hz hg a hZ (ring_actionChange h he) _
    (c.decode_omegaChange J (c.generates_descend J hz) hz a) g x

theorem Compatible.omega_iff (sep : (G.extendField L).separating)
    (hY : Graded V Y) (hz : Generates (c.omegaUp J w))
    (hg : ∀ g, hY.omegaAction D p g (c.omegaUp J w) = c.omegaUp J w)
    (a : i+p = j) (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) :
    Z.Intertwines X.rep (decode (c.generates_descend J hz) a) ↔
      ∀ (g : (G.extendField L).Point L) x,
        c.omegaChange J D j (Z.onTest L (G.restrictPoint L L g) x) =
          hY.omegaAction D j g (c.omegaChange J D j x) :=
  geometric_iff sep h hY (c.generates_descend J hz) hz hg a he _
    (c.decode_omegaChange J (c.generates_descend J hz) hz a)

end PhaseTwo.CanonicalField
