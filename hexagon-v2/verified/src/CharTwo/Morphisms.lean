import CharTwo.Affine

/-! # Pullbacks, conjugation and naturality of affine group operations -/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
  (G : AffineGroup K A) (H : AffineGroup K B) (L : AffineGroup K C)

/-- Morphisms of affine group schemes. The universal quantifier includes
nonreduced test rings. -/
structure Hom where
  pull : B →ₐ[K] A
  product : ∀ {S : Type} [CommRing S] [Algebra K S] (x y : G.Point S),
    (show H.Point S from ⟨(x * y).eval.comp pull⟩) =
      (⟨x.eval.comp pull⟩ : H.Point S) * ⟨y.eval.comp pull⟩

namespace Hom
variable {G H L}

def point (f : G.Hom H) : G.Point R →* H.Point R where
  toFun x := ⟨x.eval.comp f.pull⟩
  map_mul' := f.product
  map_one' := by
    have h := f.product (1 : G.Point R) 1
    rw [one_mul] at h
    exact (mul_right_cancel (h.symm.trans (one_mul _).symm))

@[simp] theorem point_eval (f : G.Hom H) (x : G.Point R) (b : B) :
    (f.point x).eval b = x.eval (f.pull b) := rfl

@[simp] theorem counit (f : G.Hom H) (b : B) : G.ε (f.pull b) = H.ε b :=
  congrArg (fun x : H.Point K => x.eval b) (map_one f.point)

@[simp] theorem inv (f : G.Hom H) (b : B) : f.pull (H.σ b) = G.σ (f.pull b) :=
  congrArg (fun x : H.Point A => x.eval b) (map_inv f.point G.generic).symm

theorem comul (f : G.Hom H) (b : B) :
    G.Δ (f.pull b) = Algebra.TensorProduct.map f.pull f.pull (H.Δ b) := by
  let x : G.Point (A ⊗[K] A) := ⟨includeLeft⟩
  let y : G.Point (A ⊗[K] A) := ⟨includeRight⟩
  have prod : (x * y).eval = G.Δ := by
    ext a
    rw [Point.mul_eval]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, ha, hb]
    | tmul a b =>
      rw [productMap_apply_tmul]
      change (a ⊗ₜ[K] (1 : A)) * ((1 : A) ⊗ₜ[K] b) = _
      rw [tmul_mul_tmul, mul_one, one_mul]
  rw [← prod, ← point_eval, map_mul, Point.mul_eval]
  generalize H.Δ b = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul a b =>
    rw [productMap_apply_tmul, Algebra.TensorProduct.map_tmul, point_eval, point_eval]
    change (f.pull a ⊗ₜ[K] (1 : A)) * ((1 : A) ⊗ₜ[K] f.pull b) = _
    rw [tmul_mul_tmul, mul_one, one_mul]

def id (G : AffineGroup K A) : G.Hom G where
  pull := AlgHom.id K A
  product _ _ := rfl

def comp (g : H.Hom L) (f : G.Hom H) : G.Hom L where
  pull := f.pull.comp g.pull
  product x y := map_mul (g.point.comp f.point) x y

@[simp] theorem comp_pull (g : H.Hom L) (f : G.Hom H) (c : C) :
    (g.comp f).pull c = f.pull (g.pull c) := rfl

theorem m_le (f : G.Hom H) : H.m ≤ Ideal.comap f.pull G.m := by
  intro a ha
  change G.ε (f.pull a) = 0
  rw [f.counit]
  exact ha

end Hom

variable {G}

/-- A constant point over a test algebra. -/
def base (R : Type) [CommRing R] [Algebra K R] (g : G.Point K) : G.Point R :=
  Point.extend (Algebra.ofId K R) g

@[simp] theorem extend_base (g : G.Point K) (f : R →ₐ[K] B) :
    Point.extend f (base R g) = base B g := by
  apply Point.ext
  exact AlgHom.ext fun a => f.commutes (g.eval a)

@[simp] theorem base_inv (g : G.Point K) :
    base R g⁻¹ = (base R g)⁻¹ := map_inv _ _

@[simp] theorem base_mul (g h : G.Point K) :
    base R (g * h) = base R g * base R h := map_mul _ _ _

@[simp] theorem base_one : base R (1 : G.Point K) = 1 := map_one _

/-- Conjugation on functions by pullback along `x ↦ g⁻¹ x g`. -/
def conjugate (g : G.Point K) : G.Hom G where
  pull := ((base A g)⁻¹ * G.generic * base A g).eval
  product := by
    intro R _ _ x y
    change Point.extend (x * y).eval ((base A g)⁻¹ * G.generic * base A g) =
      Point.extend x.eval ((base A g)⁻¹ * G.generic * base A g) *
      Point.extend y.eval ((base A g)⁻¹ * G.generic * base A g)
    simp only [map_mul, map_inv, extend_generic, extend_base]
    simp [mul_assoc]

@[simp] theorem conjugate_point (g : G.Point K) (x : G.Point R) :
    (conjugate g).point x = (base R g)⁻¹ * x * base R g := by
  change Point.extend x.eval ((base A g)⁻¹ * G.generic * base A g) = _
  simp only [map_mul, map_inv, extend_generic, extend_base]

@[simp] theorem conjugate_one : (conjugate (1 : G.Point K)).pull = AlgHom.id K A := by
  change ((base A (1 : G.Point K))⁻¹ * G.generic * base A 1).eval = _
  rw [base_one, inv_one, one_mul, mul_one]
  rfl

theorem conjugate_mul (g h : G.Point K) :
    (conjugate (g * h)).pull = (conjugate g).pull.comp (conjugate h).pull := by
  change ((conjugate (g * h)).point G.generic).eval =
    ((conjugate h).point ((conjugate g).point G.generic)).eval
  simp only [conjugate_point, base_mul, mul_inv_rev, mul_assoc]

end
end CharTwo.AffineGroup
