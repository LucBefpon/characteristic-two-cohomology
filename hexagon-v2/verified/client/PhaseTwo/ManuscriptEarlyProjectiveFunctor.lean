import PhaseTwo.ManuscriptEarlyProjectiveMultiply

/-! # The projective linear group functor in ratio coordinates -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

structure Ratios (R : Type) [CommRing R] where
  matrix : Space R
  valid : Valid matrix

namespace Ratios
variable (x y z : Ratios R)

@[ext] theorem ext {x y : Ratios R} (h : x.matrix = y.matrix) : x = y := by
  cases x
  cases y
  simp_all

instance : Group (Ratios R) where
  one := ⟨1,Valid.one⟩
  mul x y := ⟨x.matrix*y.matrix,x.valid.product y.valid⟩
  inv x := ⟨swap x.matrix,x.valid.inverse⟩
  mul_assoc x y z := ext (mul_assoc _ _ _)
  one_mul x := ext (one_mul _)
  mul_one x := ext (mul_one _)
  inv_mul_cancel x := ext x.valid.inverse.cancel

theorem one : (1 : Ratios R).matrix = 1 := rfl

theorem mul : (x*y).matrix = x.matrix*y.matrix := rfl

theorem inv : (x⁻¹).matrix = swap x.matrix := rfl

def map (f : R →+* S) : Ratios R →* Ratios S where
  toFun x := ⟨f.mapMatrix x.matrix,x.valid.map f⟩
  map_one' := ext (map_one f.mapMatrix)
  map_mul' _ _ := ext (map_mul f.mapMatrix _ _)

end Ratios

def projective (K : Type) [Field K] : GroupFunctor K where
  obj R _ _ := Ratios R
  group _ _ _ := inferInstance
  map u := Ratios.map u.toRingHom
  id _ _ _ _ := rfl
  comp _ _ _ := rfl

end
end PhaseTwo.Manuscript.Projective
