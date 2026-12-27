import PhaseTwo.ManuscriptLateSpRecognition

/-! # Theorem 12.6, transport along product isomorphisms -/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
variable {K A₁ A₂ B₁ B₂ : Type} [Field K]
  [CommRing A₁] [Algebra K A₁] [CommRing B₁] [Algebra K B₁]
  [CommRing A₂] [Algebra K A₂] [CommRing B₂] [Algebra K B₂]

def prodHom {G₁ : AffineGroup K A₁} {G₂ : AffineGroup K A₂}
    {H₁ : AffineGroup K B₁} {H₂ : AffineGroup K B₂}
    (f₁ : G₁.Hom H₁) (f₂ : G₂.Hom H₂) : (prodGroup G₁ G₂).Hom (prodGroup H₁ H₂) where
  pull := Algebra.TensorProduct.map f₁.pull f₂.pull
  product {R _ _} x y := by
    apply (Product.points H₁ H₂ R).injective
    rw [map_mul]
    have step (z : (prodGroup G₁ G₂).Point R) :
        Product.points H₁ H₂ R ⟨z.eval.comp (Algebra.TensorProduct.map f₁.pull f₂.pull)⟩ =
          (f₁.point (Product.points G₁ G₂ R z).1, f₂.point (Product.points G₁ G₂ R z).2) := by
      apply Prod.ext
      · apply Point.ext
        apply AlgHom.ext
        intro b
        change z.eval (Algebra.TensorProduct.map f₁.pull f₂.pull (b ⊗ₜ[K] (1 : B₂))) =
          z.eval (f₁.pull b ⊗ₜ[K] (1 : A₂))
        rw [Algebra.TensorProduct.map_tmul, map_one]
      · apply Point.ext
        apply AlgHom.ext
        intro b
        change z.eval (Algebra.TensorProduct.map f₁.pull f₂.pull ((1 : B₁) ⊗ₜ[K] b)) =
          z.eval ((1 : A₁) ⊗ₜ[K] f₂.pull b)
        rw [Algebra.TensorProduct.map_tmul, map_one]
    rw [step, step, step, map_mul, Prod.fst_mul, Prod.snd_mul, map_mul, map_mul]
    rfl

variable {G₁ : AffineGroup K A₁} {G₂ : AffineGroup K A₂}
  {H₁ : AffineGroup K B₁} {H₂ : AffineGroup K B₂}

theorem prod_left (p : G₁.Isomorphism H₁) (q : G₂.Isomorphism H₂) :
    (prodHom p.inv q.inv).comp (prodHom p.hom q.hom) = Hom.id _ := by
  apply Hom.ext
  apply Algebra.TensorProduct.ext'
  intro a b
  change Algebra.TensorProduct.map p.hom.pull q.hom.pull
      (Algebra.TensorProduct.map p.inv.pull q.inv.pull (a ⊗ₜ[K] b)) = a ⊗ₜ[K] b
  rw [Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,← Hom.comp_pull,
    ← Hom.comp_pull,p.left,q.left]
  rfl

def prodIso (p : G₁.Isomorphism H₁) (q : G₂.Isomorphism H₂) :
    (prodGroup G₁ G₂).Isomorphism (prodGroup H₁ H₂) :=
  ⟨prodHom p.hom q.hom,prodHom p.inv q.inv,prod_left p q,prod_left p.reverse q.reverse⟩
end
end PhaseTwo.ManuscriptLate.Sp
