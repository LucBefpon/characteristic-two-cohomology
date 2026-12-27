import PhaseTwo.AB
import CharTwo.SymbolPGLHopf

/-! # Recognition of a scheme centralizer, including over nonreduced algebras -/

namespace PhaseTwo.ABReview
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K A} {G : AffineGroup K B} {T : AffineGroup K C}
    {ι : L.Hom G} {τ : T.Hom G}


/-- An R-point of the centralizer commutes with the given subgroup after every
change of R-algebra. In particular this tests nonreduced points. -/
def Centralizes (τ : T.Hom G) (x : G.Point R) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra K S] (p : R →ₐ[K] S) (t : T.Point S),
    τ.point t * Point.extend p x = Point.extend p x * τ.point t

/-- The functor of points of L maps isomorphically onto the centralizer functor. -/
structure IsCentralizer (ι : L.Hom G) (τ : T.Hom G) : Prop where
  mono : ∀ {R : Type} [CommRing R] [Algebra K R], Function.Injective (ι.point (R := R))
  image : ∀ {R : Type} [CommRing R] [Algebra K R] (x : G.Point R),
    x ∈ ι.point.range ↔ Centralizes τ x

open Algebra.TensorProduct

theorem centralizes_of_universal {x : G.Point R}
    (h : let t : T.Point (R ⊗[K] C) := ⟨includeRight⟩
         let y := Point.extend (includeLeft : R →ₐ[K] R ⊗[K] C) x
         τ.point t * y = y * τ.point t) : Centralizes τ x := by
  intro S _ _ p t
  let q := lift p t.eval (fun _ _ => Commute.all _ _)
  have ht : Point.extend q (τ.point (⟨includeRight⟩ : T.Point (R ⊗[K] C))) = τ.point t := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change q ((1 : R) ⊗ₜ[K] τ.pull a) = t.eval (τ.pull a)
    rw [show q = _ from rfl,lift_tmul,map_one,one_mul]
  have hx : Point.extend q (Point.extend (includeLeft : R →ₐ[K] R ⊗[K] C) x) =
      Point.extend p x := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change q (x.eval a ⊗ₜ[K] (1 : C)) = p (x.eval a)
    rw [show q = _ from rfl,lift_tmul,map_one,mul_one]
  have he := congrArg (Point.extend q) h
  rwa [map_mul,map_mul,ht,hx] at he

theorem centralizes_of_injective {x : G.Point R} (p : R →ₐ[K] S) (hp : Function.Injective p)
    (h : Centralizes τ (Point.extend p x)) : Centralizes τ x := by
  apply centralizes_of_universal
  let f := Algebra.TensorProduct.map p (AlgHom.id K C)
  have hi : Function.Injective f := PGL2.tensor_injective hp Function.injective_id
  have hj : Function.Injective (Point.extend f (G := G)) := by
    intro y z he
    exact Point.ext (AlgHom.ext fun a => hi (congrArg (fun g => g.eval a) he))
  have ht : Point.extend f (τ.point (⟨includeRight⟩ : T.Point (R ⊗[K] C))) =
      τ.point (⟨includeRight⟩ : T.Point (S ⊗[K] C)) := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change f ((1 : R) ⊗ₜ[K] τ.pull a) = (1 : S) ⊗ₜ[K] τ.pull a
    rw [show f = _ from rfl,Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply]
  have hx : Point.extend f (Point.extend (includeLeft : R →ₐ[K] R ⊗[K] C) x) =
      Point.extend (includeLeft : S →ₐ[K] S ⊗[K] C) (Point.extend p x) := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change f (x.eval a ⊗ₜ[K] (1 : C)) = p (x.eval a) ⊗ₜ[K] (1 : C)
    rw [show f = _ from rfl,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
  apply hj
  rw [map_mul,map_mul,ht,hx]
  exact h _ _

theorem IsCentralizer.closed (h : IsCentralizer ι τ) : ι.ClosedImmersion := by
  let x : G.Point ι.pull.range := ⟨ι.pull.rangeRestrict⟩
  have hx : Centralizes τ x := by
    apply centralizes_of_injective ι.pull.range.val Subtype.val_injective
    exact (h.image _).mp ⟨L.generic,rfl⟩
  obtain ⟨y,hy⟩ := (h.image x).mpr hx
  have he : Point.extend ι.pull.range.val y = L.generic := by
    apply h.mono
    exact congrArg (Point.extend ι.pull.range.val) hy
  intro a
  have ha : (y.eval a).val = a := congrArg (fun m => m.eval a) he
  rw [← ha]
  exact (y.eval a).property


end
end PhaseTwo.ABReview
