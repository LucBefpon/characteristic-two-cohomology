import PhaseTwo.ManuscriptPolynomialProductBase

/-! # Reassociating the rank-one factors and removing the empty factor -/

noncomputable section
namespace PhaseTwo.ManuscriptPolynomial.Factors

open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo.ManuscriptLate
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}

private theorem projections (f : G.Hom L) (g : G.Hom M) (x : G.Point R) :
    let y : (prodGroup L M).Point R :=
      ⟨x.eval.comp (Algebra.TensorProduct.productMap f.pull g.pull)⟩
    (fstHom L M).point y = f.point x ∧ (sndHom L M).point y = g.point x := by
  refine ⟨Point.ext (AlgHom.ext fun b => ?_),Point.ext (AlgHom.ext fun c => ?_)⟩
  · change x.eval (Algebra.TensorProduct.productMap f.pull g.pull (b ⊗ₜ[K] (1:C))) =
      x.eval (f.pull b)
    rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,mul_one]
  change x.eval (Algebra.TensorProduct.productMap f.pull g.pull ((1:B) ⊗ₜ[K] c)) =
    x.eval (g.pull c)
  rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,one_mul]

private def join (f : G.Hom L) (g : G.Hom M) : G.Hom (prodGroup L M) where
  pull := Algebra.TensorProduct.productMap f.pull g.pull
  product x y := by
    apply Product.point_ext
    · rw [map_mul,(projections f g x).1,(projections f g y).1,(projections f g (x*y)).1,map_mul]
    rw [map_mul,(projections f g x).2,(projections f g y).2,(projections f g (x*y)).2,map_mul]

private theorem first (f : G.Hom L) (g : G.Hom M) (x : G.Point R) :
    (fstHom L M).point ((join f g).point x) = f.point x := (projections f g x).1

private theorem second (f : G.Hom L) (g : G.Hom M) (x : G.Point R) :
    (sndHom L M).point ((join f g).point x) = g.point x := (projections f g x).2

private theorem comp (f : G.Hom L) (g : L.Hom M) (x : G.Point R) :
    (g.comp f).point x = g.point (f.point x) := rfl

private theorem ident (x : G.Point R) : (Hom.id G).point x = x := rfl

def assoc (G : AffineGroup K A) (L : AffineGroup K B) (M : AffineGroup K C) :
    (prodGroup (prodGroup G L) M).Isomorphism (prodGroup G (prodGroup L M)) where
  hom := join ((fstHom G L).comp (fstHom _ M))
    (join ((sndHom G L).comp (fstHom _ M)) (sndHom _ M))
  inv := join (join (fstHom G _) ((fstHom L M).comp (sndHom G _)))
    ((sndHom L M).comp (sndHom G _))
  left := by
    apply Hom.generic_ext
    apply Product.point_ext
    · apply Product.point_ext <;> simp only [comp,first,second,ident]
    simp only [comp,second,ident]
  right := by
    apply Hom.generic_ext
    apply Product.point_ext
    · simp only [comp,first,ident]
    apply Product.point_ext <;> simp only [comp,first,second,ident]

def drop (G : AffineGroup K A) : (prodGroup (Sp.group K 0) G).Isomorphism G where
  hom := sndHom _ G
  inv := join (Sp.to_empty G) (Hom.id G)
  left := by
    apply Hom.generic_ext
    apply Product.point_ext
    · exact (Sp.empty_matrix _).trans (Sp.empty_matrix _).symm
    simp only [comp,second,ident]
  right := by
    apply Hom.generic_ext
    simp only [comp,second,ident]

end PhaseTwo.ManuscriptPolynomial.Factors
