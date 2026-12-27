import PhaseTwo.ACWord
import CharTwo.GeoConjugation

/-!
# Folded root words and detection at the identity

The infinitesimal test only asks the differentials of matrix entries
and functions fixed by the four generators to separate tangent vectors.
We will apply it to a path and to a nilpotent descent comparison.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo.Geometric

variable {K A R U : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} [CommRing R] [Algebra K R] [CommRing U] [Algebra K U]

structure Generators (G : AffineGroup K A) where
  elem : ∀ (R : Type) [CommRing R] [Algebra K R], Letter → R → G.Point R
  natural : ∀ {R U : Type} [CommRing R] [Algebra K R] [CommRing U] [Algebra K U]
    (e : R →ₐ[K] U) (l : Letter) (t : R),
    Point.extend e (elem R l t) = elem U l (e t)

def evaluate (x : G.Point R) (f : Vec A) : Vec R := fun i => x.eval (f i)

def Generators.Column (p : Generators G) (f : Vec A) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (l : Letter) (t : R) (x : G.Point R),
    evaluate (p.elem R l t * x) f = l.act t (evaluate x f)

def Generators.Fixed (p : Generators G) (a : A) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (l : Letter) (t : R) (x : G.Point R),
    (p.elem R l t * x).eval a = x.eval a

def Generators.Detects (p : Generators G) : Prop :=
  ∀ v : G.lie, (∀ a, p.Fixed a → v.val.lin a = 0) →
    (∀ f, p.Column f → ∀ i, v.val.lin (f i) = 0) → v = 0

def Generators.Kernel (p : Generators G) (x : G.Point R) : Prop :=
  (∀ a, p.Fixed a → x.eval a = (1 : G.Point R).eval a) ∧
  (∀ f, p.Column f → evaluate x f = evaluate (1 : G.Point R) f)

def Generators.product (p : Generators G) (w : Word R) : G.Point R :=
  (w.map fun a => p.elem R a.1 a.2).prod

variable {p : Generators G}

theorem Generators.product_natural (p : Generators G) (e : R →ₐ[K] U) (w : Word R) :
    Point.extend e (p.product w) = p.product (mapWord e.toRingHom w) := by
  induction w with
  | nil => exact map_one (Point.extend e)
  | cons a w ih =>
    obtain ⟨l,t⟩ := a
    change Point.extend e (p.elem R l t * p.product w) =
      p.elem U l (e t) * p.product (mapWord e.toRingHom w)
    rw [map_mul,p.natural,ih]

theorem Generators.Column.product {f : Vec A} (h : p.Column f) (w : Word R) (x : G.Point R) :
    evaluate (p.product w * x) f = play w (evaluate x f) := by
  induction w with
  | nil => rw [show p.product ([] : Word R) = 1 from rfl,one_mul]; rfl
  | cons a w ih =>
    obtain ⟨l,t⟩ := a
    change evaluate (p.elem R l t * p.product w * x) f = _
    rw [mul_assoc,h,ih,play]

theorem Generators.Fixed.product {a : A} (h : p.Fixed a) (w : Word R) (x : G.Point R) :
    (p.product w * x).eval a = x.eval a := by
  induction w with
  | nil => rw [show p.product ([] : Word R) = 1 from rfl,one_mul]
  | cons a w ih =>
    obtain ⟨l,t⟩ := a
    change (p.elem R l t * p.product w * x).eval _ = _
    rw [mul_assoc,h,ih]

def Generators.ratio (p : Generators G) (w b : Word R) : G.Point R :=
  p.product w * (p.product b)⁻¹

theorem Generators.ratio_natural (p : Generators G) (e : R →ₐ[K] U) (w b : Word R) :
    Point.extend e (p.ratio w b) =
      p.ratio (mapWord e.toRingHom w) (mapWord e.toRingHom b) := by
  rw [Generators.ratio,map_mul,map_inv,p.product_natural,p.product_natural]
  rfl

theorem Generators.Column.ratio {f : Vec A} (h : p.Column f) (w b : Word R)
    (hb : ∀ z : Vec R, play b z = z) (x : G.Point R) :
    evaluate (p.ratio w b * x) f = play w (evaluate x f) := by
  have he := h.product b ((p.product b)⁻¹ * x)
  rw [mul_inv_cancel_left,hb] at he
  rw [Generators.ratio,mul_assoc,h.product,← he]

theorem Generators.Fixed.ratio {a : A} (h : p.Fixed a) (w b : Word R) (x : G.Point R) :
    (p.ratio w b * x).eval a = x.eval a := by
  have he := h.product b ((p.product b)⁻¹ * x)
  rw [mul_inv_cancel_left] at he
  rw [Generators.ratio,mul_assoc,h.product,← he]

theorem Generators.ratio_compare (p : Generators G) (w b w' b' : Word R)
    (hb : ∀ z : Vec R, play b z = z) (hb' : ∀ z : Vec R, play b' z = z)
    (he : ∀ z : Vec R, play w z = play w' z) :
    p.Kernel (p.ratio w b * (p.ratio w' b')⁻¹) := by
  constructor
  · intro a ha
    have h := ha.ratio w' b' ((p.ratio w' b')⁻¹)
    rw [mul_inv_cancel] at h
    rw [ha.ratio,← h]
  · intro f hf
    have h := hf.ratio w' b' hb' ((p.ratio w' b')⁻¹)
    rw [mul_inv_cancel] at h
    rw [hf.ratio w b hb,he,← h]

theorem Generators.ratio_square (p : Generators G) (w b : Word R)
    (hb : ∀ z : Vec R, play b z = z) (hh : ∀ z : Vec R, play w (play w z) = z) :
    p.Kernel (p.ratio w b ^ 2) := by
  constructor
  · intro a ha
    rw [pow_two,ha.ratio]
    simpa only [mul_one] using ha.ratio w b 1
  · intro f hf
    have h := hf.ratio w b hb 1
    rw [mul_one] at h
    rw [pow_two,hf.ratio w b hb,h,hh]

end
end CharTwo.PhaseTwo.AC
