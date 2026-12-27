import PhaseTwo.ManuscriptPicardUFormula
import Mathlib.Algebra.Group.TransferInstance

/-!
# The character target of Corollary 10.3

The scoped group structure on natural characters is transported from
invertible group-like elements. Its law is pointwise on every test
algebra, including algebras with nilpotents.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

scoped instance naturalCharacterGroup (N : AffineGroup K C) : CommGroup N.NaturalCharacter :=
  (characters N).symm.commGroup

def naturalCharacters (N : AffineGroup K C) : Characters N ≃* N.NaturalCharacter :=
  (characters N).symm.mulEquiv.symm

@[simp] theorem naturalCharacters_eval (χ : Characters N) (z : N.Point T) :
    ((naturalCharacters N χ).hom T z : T) = z.eval χ.val.val := rfl

@[simp] theorem natural_mul_eval (χ ψ : N.NaturalCharacter) (z : N.Point T) :
    (χ * ψ).hom T z = χ.hom T z * ψ.hom T z := by
  change (characters N ((characters N).symm χ * (characters N).symm ψ)).hom T z = _
  rw [characters_mul,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

@[simp] theorem natural_one_eval (z : N.Point T) :
    (1 : N.NaturalCharacter).hom T z = 1 :=
  Units.ext (map_one z.eval)

def evaluateCharacter (z : N.Point T) : N.NaturalCharacter →* Tˣ where
  toFun χ := χ.hom T z
  map_one' := natural_one_eval z
  map_mul' χ ψ := natural_mul_eval χ ψ z

@[simp] theorem natural_inv_eval (χ : N.NaturalCharacter) (z : N.Point T) :
    χ⁻¹.hom T z = (χ.hom T z)⁻¹ :=
  map_inv (evaluateCharacter z) χ

theorem Cover.Formula.natural {h : Cover π} (hf : h.Formula p) :
    ∃ (_ : IsDomain (Coord p G)),
      Nonempty (ClassGroup (Coord p G) ≃* (connected π h.finite).scheme.NaturalCharacter) := by
  obtain ⟨hd,_,_,_,φ,_⟩ := hf
  exact ⟨hd,⟨φ.trans (naturalCharacters _)⟩⟩

end PhaseTwo.ManuscriptPicard.Unipotent
