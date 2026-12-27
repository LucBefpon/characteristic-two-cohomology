import PhaseTwo.ManuscriptPicardTranslation
import PhaseTwo.ManuscriptPicardUDescent

/-!
# Action on the actual reduced variety and the difference of two lifts

The preservation theorem gives a translation action on arbitrary points.
Two lifts are related by a unique element of the connected kernel,
including over algebras with infinitesimals.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

namespace Preserves

variable (h : Preserves p j)

def action : Action N (Coord p H) where
  act z g := toPoint (h _ z (point g) ⟨g,rfl⟩)
  one g := by
    apply point_injective
    rw [point_toPoint,map_one,one_mul]
  mul z w g := by
    apply point_injective
    rw [point_toPoint,point_toPoint,point_toPoint,map_mul,mul_assoc]
  natural f z g := by
    apply point_injective
    rw [point_comp,point_toPoint,point_toPoint,map_mul,point_comp]
    rfl

theorem point_act (z : N.Point T) (g : Coord p H →ₐ[K] T) :
    point (h.action.act z g) = j.point z * point g := point_toPoint _

theorem free (hj : j.ClosedImmersion) : h.action.Free := by
  intro T _ _ g z z' he
  have hh := congrArg point he
  rw [point_act,point_act] at hh
  exact hj.injective (mul_right_cancel hh)

end Preserves

namespace Cover

variable (h : Cover π) (s : Preserves p (inclusion π h.finite))

theorem over : s.action.Over (pull p π) := by
  intro T _ _ z g r
  have he : (s.action.act z g).comp (pull p π) = g.comp (pull p π) := by
    apply point_injective
    rw [point_pull,point_pull,s.point_act,map_mul,inclusion_ker,one_mul]
  exact DFunLike.congr_fun he r

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K B]

theorem fibers : s.action.Fibers (pull p π) := by
  intro T _ _ g g' he
  have hg : π.point (point g') = π.point (point g) := by
    rw [← point_pull,← point_pull]
    exact congrArg point (AlgHom.ext he).symm
  obtain ⟨z,hz⟩ := h.difference (point_power g') (point_power g) hg
  exact ⟨z,point_injective (by rw [s.point_act,hz,inv_mul_cancel_right])⟩

theorem unique_difference (T : Type) [CommRing T] [Algebra K T]
    (x y : H.Point T) (hx : On p x) (hy : On p y) (he : π.point x = π.point y) :
    ∃! z : (connected π h.finite).scheme.Point T, (inclusion π h.finite).point z * x = y := by
  obtain ⟨z,hz⟩ := h.difference hy.power hx.power he.symm
  refine ⟨z,by dsimp only; rw [hz,inv_mul_cancel_right],fun w hw => (inclusion_closed h.finite).injective ?_⟩
  rw [hz,← hw,mul_inv_cancel_right]

end Cover
end PhaseTwo.ManuscriptPicard.Unipotent
