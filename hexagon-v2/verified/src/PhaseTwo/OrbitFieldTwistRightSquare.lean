import PhaseTwo.OrbitFieldTwistRightForm
import PhaseTwo.OrbitFieldTwistTransitions

/-! # The naturality square from infinitesimal invariants to translation invariants -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit FrobeniusAction
variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}

    {p : G.Cone →ₐ[K] K} {q : G.Involutions →ₐ[K] K}
    (m : ConeForm red (ideal (G.coneAction red.smooth) p) x)
    (n : GroupForm red (ideal (G.involutionAction red.smooth) q) x)
    (f : Forms red (ideal (G.coneAction red.smooth) p)
      (ideal (G.involutionAction red.smooth) q) x)
open OrbitFieldChain
variable {E D : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]
    {y : Null ((G.extendField E).extendField D)}
    {p' : (G.extendField E).Cone →ₐ[E] E} {q' : (G.extendField E).Involutions →ₐ[E] E}
    (hp : ∀ b, p' (G.scalarCone E red.smooth b) = algebraMap K E (p b))
    (hq : ∀ b, q' (G.scalarI E b) = algebraMap K E (q b))
    (m' : ConeForm (red.extendField E)
      (ideal ((G.extendField E).coneAction (red.extendField E).smooth) p') y)
    (n' : GroupForm (red.extendField E)
      (ideal ((G.extendField E).involutionAction (red.extendField E).smooth) q') y)
open SquarePair


theorem ConeForm.right_square
    (v : ConeForm (red.extendField E)
      ((ideal (G.coneAction red.smooth) p).map (G.scalarCone E red.smooth)) y) :
    ∃ b : v.ring ≃ₐ[E] twistRight ((G.extendField E).coneAction (red.extendField E).smooth) p',
      RationalIso v.twist
        (orbitTranslation ((G.extendField E).coneAction (red.extendField E).smooth) p') b ∧
      ∀ a, b (m.toForm v a) = coneRightBase (red := red) hp (m.rightEquiv a) := by
  let := (CharTwo.Geometric.reductions (R := E) red).1
  let X := (G.extendField E).coneAction (red.extendField E).smooth
  have hi : (ideal (G.coneAction red.smooth) p).map (G.scalarCone E red.smooth) = ideal X p' :=
    ideal_map (G.scalarCone_extends E red.smooth)
      (fun _ _ _ _ _ => G.scalarCone_point E red.smooth) hp
  have step {I : Ideal (G.extendField E).Cone} (h : I = ideal X p')
      (u : ConeForm (red.extendField E) I y) :
      ∃ b : u.ring ≃ₐ[E] twistRight X p', RationalIso u.twist (orbitTranslation X p') b ∧
        ∀ z, b (u.fromExt (G.scalarExt E z)) =
          coneRightBase (red := red) hp (m.rightEquiv (m.fromExt z)) := by
    subst I
    exact ⟨u.rightEquiv,u.right_rational,fun z => (m.right_base hp u z).symm⟩
  obtain ⟨b,hb,hc⟩ := step hi v
  refine ⟨b,hb,fun a => ?_⟩
  obtain ⟨z,rfl⟩ := m.onto a
  rw [m.toForm_ext,hc]

theorem GroupForm.right_square
    (v : GroupForm (red.extendField E)
      ((ideal (G.involutionAction red.smooth) q).map (G.scalarI E)) y) :
    ∃ b : v.ring ≃ₐ[E] twistRight ((G.extendField E).involutionAction (red.extendField E).smooth) q',
      RationalIso v.twist
        (orbitTranslation ((G.extendField E).involutionAction (red.extendField E).smooth) q') b ∧
      ∀ a, b (n.toForm v a) = groupRightBase red hq (n.rightEquiv a) := by
  let := (CharTwo.Geometric.reductions (R := E) red).2
  let X := (G.extendField E).involutionAction (red.extendField E).smooth
  have hi : (ideal (G.involutionAction red.smooth) q).map (G.scalarI E) = ideal X q' :=
    ideal_map (G.scalarI_extends E) (G.scalarI_point E red.smooth) hq
  have step {I : Ideal (G.extendField E).Involutions} (h : I = ideal X q')
      (u : GroupForm (red.extendField E) I y) :
      ∃ b : u.ring ≃ₐ[E] twistRight X q', RationalIso u.twist (orbitTranslation X q') b ∧
        ∀ z, b (u.fromTate (G.scalarT E z)) =
          groupRightBase red hq (n.rightEquiv (n.fromTate z)) := by
    subst I
    exact ⟨u.rightEquiv,u.right_rational,fun z => (n.right_base hq u z).symm⟩
  obtain ⟨b,hb,hc⟩ := step hi v
  refine ⟨b,hb,fun a => ?_⟩
  obtain ⟨z,rfl⟩ := n.tate_onto a
  rw [n.toForm_tate,hc]

end
end PhaseTwo.OrbitField
