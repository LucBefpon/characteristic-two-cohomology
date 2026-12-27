import PhaseTwo.ManuscriptPicardUShrink

/-!
# Product charts for the split Springer presentation

Each chart represents a product. The transition diagram uses two
successive binary products, first with the unipotent radical and
then with the Borel. We keep the product coordinates abstract during
the calculation and instantiate them with tensor products at the end.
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

structure Product (K A C S : Type) [Field K] [CommRing A] [Algebra K A]
    [CommRing C] [Algebra K C] [CommRing S] [Algebra K S] where
  left : A →ₐ[K] S
  right : C →ₐ[K] S
  join {T : Type} [CommRing T] [Algebra K T] : (A →ₐ[K] T) → (C →ₐ[K] T) → (S →ₐ[K] T)
  first {T : Type} [CommRing T] [Algebra K T] (f : A →ₐ[K] T) (g : C →ₐ[K] T) :
    (join f g).comp left = f
  second {T : Type} [CommRing T] [Algebra K T] (f : A →ₐ[K] T) (g : C →ₐ[K] T) :
    (join f g).comp right = g
  unique {T : Type} [CommRing T] [Algebra K T] {f g : S →ₐ[K] T} :
    f.comp left = g.comp left → f.comp right = g.comp right → f = g

namespace Product

def tensor (K A C : Type) [Field K] [CommRing A] [Algebra K A] [CommRing C] [Algebra K C] :
    Product K A C (A ⊗[K] C) where
  left := includeLeft
  right := includeRight
  join := productMap
  first f g := AlgHom.ext (product_left f g)
  second f g := AlgHom.ext (product_right f g)
  unique := by
    intro T _ _ f g h₁ h₂
    apply Algebra.TensorProduct.ext'
    intro a c
    rw [show a ⊗ₜ[K] c = (a ⊗ₜ[K] (1:C)) * ((1:A) ⊗ₜ[K] c) from by
      rw [tmul_mul_tmul,mul_one,one_mul],map_mul,map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun h₁ a) (DFunLike.congr_fun h₂ c)

variable (P : Product K A C S)

theorem natural (f : A →ₐ[K] R) (g : C →ₐ[K] R) (l : R →ₐ[K] T) :
    l.comp (P.join f g) = P.join (l.comp f) (l.comp g) := by
  apply P.unique
  · rw [AlgHom.comp_assoc,P.first,P.first]
  rw [AlgHom.comp_assoc,P.second,P.second]

def outer (G : AffineGroup K A) (l : S →ₐ[K] T) : G.Point T := ⟨l.comp P.left⟩
def inner (N : AffineGroup K C) (l : S →ₐ[K] T) : N.Point T := ⟨l.comp P.right⟩

def pair (g : G.Point T) (u : N.Point T) : S →ₐ[K] T := P.join g.eval u.eval

theorem outer_pair (g : G.Point T) (u : N.Point T) :
    P.outer G (P.pair g u) = g := Point.ext (P.first _ _)

theorem inner_pair (g : G.Point T) (u : N.Point T) :
    P.inner N (P.pair g u) = u := Point.ext (P.second _ _)

theorem ext {f h : S →ₐ[K] T}
    (he : P.outer G f = P.outer G h) (hu : P.inner N f = P.inner N h) : f = h :=
  P.unique (congrArg Point.eval he) (congrArg Point.eval hu)

theorem pair_comp (g : G.Point R) (u : N.Point R) (h : R →ₐ[K] T) :
    h.comp (P.pair g u) = P.pair (Point.extend h g) (Point.extend h u) :=
  P.natural _ _ _

theorem pair_eta (G : AffineGroup K A) (N : AffineGroup K C) (f : S →ₐ[K] T) :
    P.pair (P.outer G f) (P.inner N f) = f := P.unique (P.first _ _) (P.second _ _)

end Product
end PhaseTwo.ManuscriptPicard.Unipotent
