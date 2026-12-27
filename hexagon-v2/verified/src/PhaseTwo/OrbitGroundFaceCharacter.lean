import PhaseTwo.OrbitGroundFaceGroup
import PhaseTwo.GroundCharacterSeries
import PhaseTwo.RepCFaceCharacter

/-! # Characters on the actual polynomial pieces of the two arbitrary-field invariant rings -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 210000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
variable [CharP K 2] [Algebra.FiniteType K A]
open OrbitField
variable {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
open GroundSection GroundCharacter CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension2C.PoincareOrbits
variable {F : (G.extendField L).Flag} {d : F.Data} {P : Finset F.P}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist} (hs : UpperField.Matches F σ)
    (h : OrbitField.Face.{0} f d P)


theorem cone_finite (q : ℕ) : Module.Finite K (c.polynomial q) := by
  have he : c.polynomial q = (G.FirstExtq q).map c.fromExt.toLinearMap :=
    Submodule.ext fun a => c.polynomial_lift q a
  rw [he]
  let := ABDimension.finite_degree red q
  exact Module.Finite.map _ _

theorem group_finite (q : ℕ) : Module.Finite K (groupPolynomial g q) := by
  let := ABDimension.tate_finite red q
  exact Module.Finite.map _ _

theorem equiv_map (q : ℕ) :
    (f.cone.polynomial q).map f.equiv.toLinearMap = groupPolynomial f.group q := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (equiv_polynomial f q x).mpr hx
  intro y hy
  obtain ⟨x,rfl⟩ := f.equiv.surjective y
  exact ⟨x,(equiv_polynomial f q x).mp hy,rfl⟩

variable {r : ℕ} (τ : (splitTorus K r).Hom G.frobeniusTwist)

def coneChar (q : ℕ) : AddMonoidAlgebra ℤ (Lattice r) :=
  characterOf τ c.twist (c.polynomial q) (cone_finite c q)

def groupChar (q : ℕ) : AddMonoidAlgebra ℤ (Lattice r) :=
  characterOf τ g.twist (groupPolynomial g q) (group_finite g q)

theorem same_character (q : ℕ) : coneChar f.cone τ q = groupChar f.group τ q :=
  by_iso τ (e := f.equiv) f.twist_rational (equiv_map f q) _ _

def coneGeometric :
    UpperField.Geometric c.twist (onLieRing (red.extendField L) x) c.scalar :=
  UpperField.geometric red.smooth c.scalar_extends c.twist_scalar
    (geometricCone_factor (red.extendField L) x)

include hs h in
theorem cone_rank (q : ℕ) (a : F.P) :
    Module.finrank K ↥(f.cone.polynomial q ⊓ GroundCharacter.space σ f.cone.twist a) =
      Module.finrank L ↥((Untwist.sub (Orbit.polynomial (red.extendField L) x q)) ⊓
        d.schemeWeight (firstUntwist (lieAct (red.extendField L) x) (red.extendField L).smooth).rep a) :=
  GroundCharacter.rank hs (coneGeometric f.cone) d (f.cone.polynomial q)
    (congrArg Untwist.sub (f.cone.polynomial_base q))
    ((Rep.face_character (red.extendField L) x h.stable h.cone h.group).finite q) a

end
end PhaseTwo.OrbitGroundFace
