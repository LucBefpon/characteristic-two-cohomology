import CharTwo.VertexStageOrbit
import CharTwo.VertexStageCoaction
import CharTwo.VertexDirectOrdinaryAction

/-!
# Rational representations on each Ext group and its geometric colimit

First obtain the rational action on the entire ordinary Ext group.
Homogeneous Ext groups inherit it by restriction. Every element of
local cohomology is represented at one stage, so its orbit is regular too.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct AffineGroup
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    (L : Internal U) (h : Graded U X) {m n : ℕ} {j : ℤ}

def localPoint (n : ℕ) (j : ℤ) : G.Point K →* Module.End K (LocalCohomology U n j) where
  toFun g := h.localAction g n j
  map_one' := LinearMap.ext (h.localAction_one n j)
  map_mul' a b := LinearMap.ext (h.localAction_mul a b n j)

def degreePoint (m n : ℕ) (j : ℤ) : G.Point K →* Module.End K (Degree U m n j) where
  toFun g := (allAct h m n g).restrict fun _ hx => degree_act h g hx
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    change allAct h m n 1 x.val = x.val
    rw [map_one,one_apply_eq_self])
  map_mul' a b := LinearMap.ext fun x => Subtype.ext (by
    change allAct h m n (a*b) x.val = allAct h m n a (allAct h m n b x.val)
    rw [map_mul];rfl)

variable [CharP K 2] [IsNoetherianRing R]
include L

theorem ordinary_regular (x : All U m n) : Regular (fun g => allAct h m n g x) := by
  obtain ⟨z,rfl⟩ := allClass_surjective U _ _ x
  exact Family.ext_orbit L n (sourcePresentation L m) (Family.source h m) z

theorem degree_regular (x : Degree U m n j) : Regular (fun g => degreePoint h m n j g x) :=
  Regular.inject (forget U m n j).range.subtype (forget U m n j).range.subtype_injective
    (ordinary_regular L h x.val)

theorem piece_regular (x : Piece U m n j) : Regular (fun g => act h m n j g x) :=
  Regular.inject (forget U m n j) (forget_injective L _ _ _)
    ((ordinary_regular L h (forget U m n j x)).congr fun g => (forget_act h g x).symm)

theorem local_regular (x : LocalCohomology U n j) :
    Regular (fun g => localPoint h n j g x) := by
  obtain ⟨k,y,rfl⟩ := represent x
  exact ((piece_regular L h y).map (inclusion U k n j)).congr fun g => inclusion_act h g y

end
end CharTwo.Canonical.Stage
