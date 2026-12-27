import PhaseTwo.ManuscriptPicardUpper

/-!
# Borel transitions for the Springer morphism

We use the change (g,u) ↦ (gb,b⁻¹ub). Preservation of the unipotent
radical on geometric points suffices to construct the transition,
since the whole product carrying the parameters is reduced.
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

def Normalizes (i : N.Hom G) (j : H.Hom G) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (b : H.Point L) (u : N.Point L),
    (j.point b)⁻¹ * i.point u * j.point b ∈ (i.point (R := L)).range

theorem Normalizes.reduced (hn : Normalizes i j) (hi : i.ClosedImmersion) [IsReduced T]
    (b : H.Point T) (u : N.Point T) :
    (j.point b)⁻¹ * i.point u * j.point b ∈ (i.point (R := T)).range := by
  apply (hi.points _).mpr
  intro a ha
  apply IsNilpotent.eq_zero
  apply geometric_nilpotent (K := K)
  intro L _ _ _ g
  change (Point.extend g ((j.point b)⁻¹ * i.point u * j.point b)).eval a = 0
  rw [map_mul,map_mul,map_inv]
  exact (hi.points _).mp (hn L (Point.extend g b) (Point.extend g u)) ha

/-- A pair of charts on a transition space. -/
structure Transition (P : Product K A C S) (Q : Product K S B D)
    (i : N.Hom G) (j : H.Hom G) (r : S →ₐ[K] D) : Prop where
  outer : P.outer G r = P.outer G Q.left * j.point (⟨Q.right⟩ : H.Point D)
  inner : i.point (P.inner N r) = (j.point (⟨Q.right⟩ : H.Point D))⁻¹ *
    i.point (P.inner N Q.left) * j.point (⟨Q.right⟩ : H.Point D)

variable {P : Product K A C S} {Q : Product K S B D} {r : S →ₐ[K] D}

namespace Transition

theorem exists_right [IsReduced D] (P : Product K A C S) (Q : Product K S B D)
    (hi : i.ClosedImmersion) (hn : Normalizes i j) :
    ∃ r, Transition P Q i j r := by
  let b : H.Point D := ⟨Q.right⟩
  obtain ⟨v,hv⟩ := hn.reduced hi b (P.inner N Q.left)
  refine ⟨P.pair (P.outer G Q.left * j.point b) v,?_⟩
  exact ⟨P.outer_pair _ _,by rw [P.inner_pair]; exact hv⟩

variable (d : Transition P Q i j r)

include d in
theorem image : P.image i r = P.image i Q.left := by
  rw [Product.image,d.outer,d.inner,Product.image]
  group

include d in
theorem over [IsDomain S] (u : Upper p i) :
    Q.left.comp (u.project P) = r.comp (u.project P) := by
  apply point_injective
  rw [u.point_project,u.point_project,d.image]

include d in
theorem outer_apply (f : S →ₐ[K] T) (b : H.Point T) :
    P.outer G ((Q.join f b.eval).comp r) = P.outer G f * j.point b := by
  let k := Q.join f b.eval
  change Point.extend k (P.outer G r) = _
  rw [d.outer,map_mul]
  have he : k.comp Q.left = f := Q.first _ _
  have hb : k.comp Q.right = b.eval := Q.second _ _
  exact congrArg₂ (· * ·) (congrArg (P.outer G) he)
    (congrArg j.point (Point.ext hb))

include d in
theorem inner_apply (f : S →ₐ[K] T) (b : H.Point T) :
    i.point (P.inner N ((Q.join f b.eval).comp r)) =
      (j.point b)⁻¹ * i.point (P.inner N f) * j.point b := by
  let k := Q.join f b.eval
  change Point.extend k (i.point (P.inner N r)) = _
  have he : k.comp Q.left = f := Q.first _ _
  have hb : Point.extend k (j.point (⟨Q.right⟩ : H.Point D)) = j.point b :=
    congrArg j.point (Point.ext (Q.second _ _))
  rw [d.inner,map_mul,map_mul,map_inv,hb]
  exact congrArg (fun u => (j.point b)⁻¹ * i.point u * j.point b) (congrArg (P.inner N) he)

include d in
theorem zero_right (hi : i.ClosedImmersion) :
    (Q.join (P.drop G N Q.left) Q.right).comp r = P.drop G N r := by
  let b : H.Point D := ⟨Q.right⟩
  change (Q.join (P.drop G N Q.left) b.eval).comp r = _
  apply P.ext (G := G) (N := N)
  · rw [d.outer_apply,Product.drop,Product.drop,P.outer_pair,P.outer_pair,d.outer]
  apply hi.injective
  rw [d.inner_apply,Product.drop,Product.drop,P.inner_pair,P.inner_pair,map_one,
    mul_one,inv_mul_cancel]

end Transition
end PhaseTwo.ManuscriptPicard.Unipotent
