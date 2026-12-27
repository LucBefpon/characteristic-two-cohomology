import PhaseTwo.ParityPath
import CharTwo.EvaluationMaps
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.Squarefree.Basic

/-!
# Polynomial tests for the contraction obstruction

Only eight regular functions on the group, with one quadratic relation,
and an involution over the coordinate ring of D are required. This
formulation also works with a common denominator cleared on a cell.
-/
namespace PhaseTwo.Parity
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ChowObstruction
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k A F : Type} [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    {M : AffineGroup k A}

def values (F : Type) [Field F] [Algebra k F] {R : Type} [CommRing R]
    [Algebra k R] [Algebra F R] [IsScalarTower k F R] (x : M.Point R) :
    F ⊗[k] A →ₐ[F] R where
  toRingHom := (productMap ((Algebra.ofId F R).restrictScalars k) x.eval).toRingHom
  commutes' := by
    intro r
    change productMap ((Algebra.ofId F R).restrictScalars k) x.eval (r ⊗ₜ[k] 1) = _
    rw [productMap_apply_tmul,map_one,mul_one]
    rfl

theorem values_tmul {R : Type} [CommRing R] [Algebra k R] [Algebra F R]
    [IsScalarTower k F R] (x : M.Point R) (r : F) (y : A) :
    values F x (r ⊗ₜ[k] y) = algebraMap F R r * x.eval y :=
  rfl

/-- A test on a reductive group or on a Levi subgroup. -/
structure Test (M : AffineGroup k A) (a b : F) where
  x : M.Point (Three a b)
  involution : x^2 = 1
  u : Fin 4 → F ⊗[k] A
  v : Fin 4 → F ⊗[k] A
  singular : quad a b u v = 0
  transverse : ∀ i, values F x (u i) = universal a b i
  regular : values F x (v 0) = 1

abbrev Imperfect (k : Type) [Field k] := FractionRing (MvPolynomial (Fin 2) k)

abbrev parameter (k : Type) [Field k] (i : Fin 2) : Imperfect k :=
  algebraMap (MvPolynomial (Fin 2) k) (Imperfect k) (MvPolynomial.X i)

abbrev RationalTest (M : AffineGroup k A) := Test M (parameter k 0) (parameter k 1)

theorem three_reduced [CharP F 2] (a b : F) : IsReduced (Three a b) := by
  let p := chowPoly a b 1 0 0 0
  have hs : Squarefree p := by
    rintro x ⟨y,he⟩
    have hd : MvPolynomial.pderiv (0 : Fin 4) p = 1 := chowPoly_pderiv_zero a b 0 0 0
    apply isUnit_of_dvd_one
    rw [← hd,he,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul]
    apply dvd_add
    · exact dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_iff_span_singleton.mp hs.isRadical)

end
end PhaseTwo.Parity
