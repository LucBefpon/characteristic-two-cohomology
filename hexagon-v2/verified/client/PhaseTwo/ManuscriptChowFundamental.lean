import PhaseTwo.ManuscriptChowPrimeFiltration

/-!
# The fundamental cycle of a closed subscheme in codimension three
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

variable (F) [Algebra.FiniteType F R]

def fundamental (I : Ideal R) (h : (codimThree F R).bound I) : IntegralCycles F R :=
  (prime_filtration I h).choose

theorem measures (I : Ideal R) (h : (codimThree F R).bound I) :
    Measures I (fundamental F I h) := (prime_filtration I h).choose_spec.1

theorem prime_cl (I : Ideal R) (h : (codimThree F R).bound I) :
    primeMap F R (fundamental F I h) = cl F _ I h := (prime_filtration I h).choose_spec.2

theorem fundamental_prime (P : Component F R) :
    fundamental F P.val (Or.inr P.property.2.le) = Finsupp.single P 1 :=
  (measures F _ _).unique (measures_prime P)

theorem fundamental_lower (I : Ideal R) (h : (codimThree F R).bound I)
    (l : (codimThree F R).lower I) : fundamental F I h = 0 :=
  (measures F _ _).unique (measures_lower l)

theorem fundamental_split (I : Ideal R) (x : R)
    (h : (codimThree F R).bound I) (g : (codimThree F R).bound (residual I x))
    (f : (codimThree F R).bound (cut I x)) :
    fundamental F I h = fundamental F (residual I x) g + fundamental F (cut I x) f :=
  (measures F _ _).unique (measures_sum (measures F _ _) (measures F _ _))

end
end PhaseTwo.ManuscriptChow
