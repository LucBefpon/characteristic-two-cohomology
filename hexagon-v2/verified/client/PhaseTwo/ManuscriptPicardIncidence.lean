import PhaseTwo.ManuscriptPicardFlags

/-!
# The generic incidence condition in the split Springer presentation

On the generic fiber two flags with compatible unipotent-radical
coordinates coincide. This condition is imposed scheme-theoretically.
The second map is then transitive over the generic fiber and both
transition maps are compatible with contraction at zero.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T S D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {j : H.Hom G} {i : N.Hom G} {p : ℕ}

/-- A point over the generic point of the unipotent locus.
The test ring may contain nilpotents. -/
def GenericAt (p : ℕ) (x : G.Point T) : Prop := ∀ a, a ∉ ideal p G → IsUnit (x.eval a)

def UniqueFlag (p : ℕ) (i : N.Hom G) (j : H.Hom G) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (g h : G.Point T) (u v : N.Point T),
    g * i.point u * g⁻¹ = h * i.point v * h⁻¹ → GenericAt p (g * i.point u * g⁻¹) →
      g⁻¹ * h ∈ (j.point (R := T)).range

namespace Transition

variable {P : Product K A C S} {Q : Product K S B D} {r : S →ₐ[K] D}
    (d : Transition P Q i j r) [IsDomain S] (u : Upper p i)

include d in
theorem transitive (hu : UniqueFlag p i j) :
    GenericTransitive (u.project P) Q.left r := by
  intro T _ _ f g hf ht
  have he : P.image i f = P.image i g := by
    rw [← u.point_project,← u.point_project]
    exact congrArg point (AlgHom.ext hf)
  have hgen : GenericAt p (P.image i f) := by
    intro a ha
    rw [← u.point_project,point_eval,AlgHom.comp_apply]
    exact ht _ fun he => ha (Ideal.Quotient.eq_zero_iff_mem.mp he)
  obtain ⟨b,hb⟩ := hu T (P.outer G f) (P.outer G g) (P.inner N f) (P.inner N g) he hgen
  refine ⟨Q.join f b.eval,(Q.first _ _).symm,P.ext (G := G) (N := N) ?_ ?_⟩
  · rw [d.outer_apply,hb,mul_inv_cancel_left]
  apply u.closed.injective
  rw [d.inner_apply,hb]
  unfold Product.image at he
  calc
    _ = (P.outer G g)⁻¹ * (P.outer G g * i.point (P.inner N g) * (P.outer G g)⁻¹) *
          P.outer G g := by group
    _ = _ := by rw [← he]; group

theorem collapse (s : Shrink N) (a : Coord p G) :
    ∃ c : K, ((P.line G s (AlgHom.id K _)) (u.project P a)).eval 0 = algebraMap K S c := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) a
  refine ⟨G.ε b,?_⟩
  change ((Path.ev K 0).comp (P.line G s (AlgHom.id K _))) (u.project P (restrict p G b)) = _
  rw [P.line_zero]
  change (point ((P.drop G N (AlgHom.id K _)).comp (u.project P))).eval b = _
  rw [u.point_project,P.image_drop,Point.one_eval]

include d in
theorem presentation : Nonempty (Presentation (u.project P) Q.left r) := by
  obtain ⟨s⟩ := u.space.shrink
  refine ⟨{
    d := P.line G s (AlgHom.id K _)
    one := fun a => DFunLike.congr_fun (P.line_one G s (AlgHom.id K _)) a
    zero := collapse u s
    over := fun a => DFunLike.congr_fun (d.over u) a
    e := P.moving Q G s
    one' := fun a => DFunLike.congr_fun (P.moving_one Q G s) a
    left := ?_
    right := ?_ }⟩
  · intro a
    have he : ((Path.ev K 0).comp (P.moving Q G s)).comp Q.left =
        Q.left.comp ((Path.ev K 0).comp (P.line G s (AlgHom.id K _))) := by
      rw [P.moving_zero,Q.first,P.line_zero,P.drop_comp]
      rfl
    exact DFunLike.congr_fun he a
  intro a
  have he : ((Path.ev K 0).comp (P.moving Q G s)).comp r =
      r.comp ((Path.ev K 0).comp (P.line G s (AlgHom.id K _))) := by
    rw [P.moving_zero,d.zero_right u.closed,P.line_zero,P.drop_comp]
    rfl
  exact DFunLike.congr_fun he a

end Transition
end PhaseTwo.ManuscriptPicard.Unipotent
