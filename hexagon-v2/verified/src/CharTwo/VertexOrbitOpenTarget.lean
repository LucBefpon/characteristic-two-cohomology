import CharTwo.VertexOrbitOpenRelation

/-!
# Test functors admitting effective descent

The universal property below will hold for *every* functor on affine
test rings satisfying descent for a single faithfully flat finitely
presented map. This includes every fppf sheaf. No topology, locality
or representability conditions on the target are used beyond this.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

structure Target (K : Type) [Field K] where
  obj : ∀ (S : Type) [CommRing S] [Algebra K S], Type
  map : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T],
    (S →ₐ[K] T) → obj S → obj T
  id : ∀ {S : Type} [CommRing S] [Algebra K S] (x : obj S), map (AlgHom.id K S) x = x
  comp : ∀ {S T W : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [CommRing W] [Algebra K W] (v : T →ₐ[K] W) (u : S →ₐ[K] T) (x : obj S),
    map (v.comp u) x = map v (map u x)
  descent : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (u : S →ₐ[K] T), Fppf u.toRingHom → ∀ x : obj T,
    (∀ {W : Type} [CommRing W] [Algebra K W] (a b : T →ₐ[K] W),
      a.comp u = b.comp u → map a x = map b x) →
      ∃! y : obj S, map u y = x

structure Morphism (P Q : Target K) where
  app : ∀ {S : Type} [CommRing S] [Algebra K S], P.obj S → Q.obj S
  nat : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (v : S →ₐ[K] T) (x : P.obj S), Q.map v (app x) = app (P.map v x)

variable {P Q R : Target K}

def Morphism.comp (f : Morphism Q R) (g : Morphism P Q) : Morphism P R where
  app x := f.app (g.app x)
  nat v x := by rw [f.nat,g.nat]

theorem Morphism.ext {f g : Morphism P Q}
    (he : ∀ {S : Type} [CommRing S] [Algebra K S] (x : P.obj S), f.app x = g.app x) :
    f = g := by
  cases f
  cases g
  congr 1
  funext S _ _ x
  exact he x

abbrev affine (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A] : Target K where
  obj S _ _ := A →ₐ[K] S
  map u x := u.comp x
  id _ := rfl
  comp _ _ _ := rfl
  descent _ hu x h := hu.descend x h

abbrev represented (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B]
    (U : Set B) : Target K where
  obj S _ _ := Test K U S
  map := push
  id _ := rfl
  comp _ _ _ := rfl
  descent := by
    intro S T _ _ _ _ u hu x h
    obtain ⟨p,hp,hq⟩ := hu.descend x.val (fun a b he => congrArg Subtype.val (h a b he))
    exact ⟨⟨p,hu.detect (by rw [hp];exact x.property)⟩,Subtype.ext hp,
      fun q hq' => Subtype.ext (hq q.val (congrArg Subtype.val hq'))⟩

open AffineGroup

abbrev groupFunctor (G : AffineGroup K A) : Target K where
  obj S _ _ := G.Point S
  map u x := Point.extend u x
  id _ := rfl
  comp _ _ _ := rfl
  descent := by
    intro S T _ _ _ _ u hu x h
    obtain ⟨p,hp,hq⟩ := hu.descend x.eval (fun a b he => congrArg Point.eval (h a b he))
    exact ⟨⟨p⟩,Point.ext hp,fun q hq' => Point.ext (hq q.eval (congrArg Point.eval hq'))⟩

/-- A natural transformation admitting, over every affine test object,
an affine fppf pullback with its universal property. -/
def Covered (m : Morphism P Q) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra K S] (q : Q.obj S),
  ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (u : S →ₐ[K] T) (x : P.obj T),
    Fppf u.toRingHom ∧ Q.map u q = m.app x ∧
    ∀ {W : Type} [CommRing W] [Algebra K W] (l : S →ₐ[K] W) (z : P.obj W),
      Q.map l q = m.app z → ∃! f : T →ₐ[K] W, f.comp u = l ∧ P.map f x = z

def Constant (m : Morphism P Q) (φ : Morphism P R) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra K S] (x y : P.obj S),
    m.app x = m.app y → φ.app x = φ.app y

end
end CharTwo.OrbitOpen
