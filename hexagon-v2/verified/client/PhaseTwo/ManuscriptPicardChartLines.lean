import PhaseTwo.ManuscriptPicardChart

/-!
# Contractions on the product and on the Borel transition space

The first coordinate in a pair (g,u) stays fixed and the second
runs from one to u. The transition also keeps its Borel term fixed.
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

namespace Product

variable (P : Product K A C S)

def line (G : AffineGroup K A) (s : Shrink N) (l : S →ₐ[K] T) :
    S →ₐ[K] T[X] :=
  P.pair (Path.fixed (P.outer G l)) (s.move (P.inner N l))

def drop (G : AffineGroup K A) (N : AffineGroup K C) (l : S →ₐ[K] T) :
    S →ₐ[K] T := P.pair (P.outer G l) (1 : N.Point T)

theorem drop_comp (G : AffineGroup K A) (N : AffineGroup K C)
    (l : S →ₐ[K] R) (f : R →ₐ[K] T) :
    f.comp (P.drop G N l) = P.drop G N (f.comp l) := by
  rw [drop,pair_comp,map_one]
  rfl

theorem line_zero (G : AffineGroup K A) (s : Shrink N) (l : S →ₐ[K] T) :
    (Path.ev K (0:T)).comp (P.line G s l) = P.drop G N l := by
  rw [line,pair_comp,Path.ev_fixed,s.at_zero]
  rfl

theorem line_one (G : AffineGroup K A) (s : Shrink N) (l : S →ₐ[K] T) :
    (Path.ev K (1:T)).comp (P.line G s l) = l := by
  rw [line,pair_comp,Path.ev_fixed,s.at_one,pair_eta]

variable (Q : Product K S B D)

def moving (G : AffineGroup K A) (s : Shrink N) : D →ₐ[K] D[X] :=
  Q.join (P.line G s Q.left) (Polynomial.CAlgHom.comp Q.right)

theorem moving_one (G : AffineGroup K A) (s : Shrink N) :
    (Path.ev K 1).comp (P.moving Q G s) = AlgHom.id K _ := by
  apply Q.unique
  · rw [moving,AlgHom.comp_assoc,Q.first,P.line_one]
    rfl
  rw [moving,AlgHom.comp_assoc,Q.second]
  exact AlgHom.ext fun _ => Polynomial.eval_C

theorem moving_zero (G : AffineGroup K A) (s : Shrink N) :
    (Path.ev K 0).comp (P.moving Q G s) = Q.join (P.drop G N Q.left) Q.right := by
  apply Q.unique
  · rw [moving,AlgHom.comp_assoc,Q.first,Q.first,P.line_zero]
  rw [moving,AlgHom.comp_assoc,Q.second,Q.second]
  exact AlgHom.ext fun _ => Polynomial.eval_C

end Product
end PhaseTwo.ManuscriptPicard.Unipotent
