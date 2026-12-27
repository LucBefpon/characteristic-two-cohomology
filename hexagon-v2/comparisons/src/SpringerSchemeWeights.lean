import SpringerCharacterModel

/-!
# The intrinsic translation equation for a character

Use the actual subgroup embedding and maps to the rank-one split
torus. The condition compares every pair of points related by
translation on every test algebra, retaining infinitesimal points.
-/
noncomputable section
namespace SpringerSchemeWeights
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical PhaseTwo.ManuscriptPicard.Unipotent SpringerCharacterModel
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 120000

variable {K A B C T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing T] [Algebra K T]
    {Y : AffineGroup K A} {N : AffineGroup K B} {D : AffineGroup K C}
    {i : N.Hom Y} {j : D.Hom Y} {p : ℕ}

def Transforms (p : ℕ) (j : D.Hom Y) (χ : D.Hom (splitTorus K 1)) (a : Coord p Y) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (z : D.Point T) (g g' : Coord p Y →ₐ[K] T),
    point g' = j.point z * point g →
      g' a = (SpringerCharacterModel.units K T (χ.point z) : T) * g a

def move (e : N.Isomorphism D) : Characters N ≃* D.Hom (splitTorus K 1) :=
  ((naturalCharacters N).trans (SpringerCharacterModel.transport e)).trans
    (SpringerCharacterModel.characters D)

theorem move_eval (e : N.Isomorphism D) (χ : Characters N) (z : D.Point T) :
    (SpringerCharacterModel.units K T ((move e χ).point z) : T) =
      (e.inv.point z).eval χ.val.val := by
  unfold move
  rw [MulEquiv.trans_apply,SpringerCharacterModel.evaluate]
  rfl

theorem factor_point {u : N.Hom D} (he : j.comp u = i) (z : N.Point T) :
    j.point (u.point z) = i.point z := by
  change (j.comp u).point z = i.point z
  rw [he]

theorem inverse (e : N.Isomorphism D) (z : N.Point T) : e.inv.point (e.hom.point z) = z := by
  change (e.inv.comp e.hom).point z = z
  rw [e.left]
  rfl

variable (e : N.Isomorphism D) (he : j.comp e.hom = i)
include he

theorem reverse_inclusion : i.comp e.inv = j := by
  rw [←he]
  change j.comp (e.hom.comp e.inv) = _
  rw [e.right]
  rfl

theorem preserves (s : Preserves p i) : Preserves p j := by
  intro T _ _ z x hx
  rw [←factor_point (reverse_inclusion e he) z]
  exact s T (e.inv.point z) x hx

theorem weight (s : Preserves p i) (χ : Characters N) (a : Coord p Y) :
    s.action.Weight χ a ↔ Transforms p j (move e χ) a := by
  constructor
  · intro h T _ _ z g g' hg
    have eq : g' = s.action.act (e.inv.point z) g := by
      apply point_injective
      rw [hg,s.point_act,factor_point (reverse_inclusion e he)]
    rw [eq,move_eval]
    exact h T (e.inv.point z) g
  intro h T _ _ z g
  have hh := h T (e.hom.point z) g (s.action.act z g) (by
    rw [s.point_act,factor_point he])
  rwa [move_eval,inverse] at hh

#print axioms move
#print axioms move_eval
#print axioms preserves
#print axioms weight
end SpringerSchemeWeights
