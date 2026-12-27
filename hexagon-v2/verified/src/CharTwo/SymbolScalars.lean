import CharTwo.SymbolGraded
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Ground-field structures on fixed rings, Tate quotients and associated graded rings -/

namespace CharTwo.Symbol
open Frontier.Tate
set_option autoImplicit false
noncomputable section

variable {A : Type*} [CommRing A]
variable (W : ℕ → Ideal A) [Filtration W]

/-- Constant terms in the associated graded. The kernel is `W 1`. -/
def grBase : A →+* Gr W where
  toFun a := term W 0 a (mem_zero W a)
  map_one' := term_one W _
  map_zero' := term_zero W _ _
  map_add' _ _ := (term_add W _ _).symm
  map_mul' a b := (term_mul W (mem_zero W a) (mem_zero W b)).symm

variable (K : Type*) [CommRing K] [Algebra K A]

instance grAlgebra : Algebra K (Gr W) :=
  ((grBase W).comp (algebraMap K A)).toAlgebra

theorem gr_algebraMap (k : K) :
    algebraMap K (Gr W) k = term W 0 (algebraMap K A k) (mem_zero W _) := rfl

/-- An endomorphism preserving the ground field fixes every scalar. -/
class Fixes (s : A →+* A) : Prop where
  scalar : ∀ k : K, s (algebraMap K A k) = algebraMap K A k

instance algHomFixes (s : A →ₐ[K] A) : Fixes K s.toRingHom where
  scalar := s.commutes

variable (s : A →+* A) [Fixes K s]

def fixedScalar : K →+* fixedRing s :=
  (algebraMap K A).codRestrict _ (Fixes.scalar (s := s))

instance fixedAlgebra : Algebra K (fixedRing s) := (fixedScalar K s).toAlgebra

theorem fixed_algebraMap (k : K) :
    (algebraMap K (fixedRing s) k).val = algebraMap K A k := rfl

theorem tate_algebraMap (k : K) :
    algebraMap K (Tate s) k = cls s (fixedScalar K s k) := rfl

def clsAlg : fixedRing s →ₐ[K] Tate s := Ideal.Quotient.mkₐ K (normIdeal s)

end
end CharTwo.Symbol
