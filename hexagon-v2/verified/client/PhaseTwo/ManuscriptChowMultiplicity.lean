import PhaseTwo.ManuscriptChowLocalLengths
import PhaseTwo.ManuscriptChowDimensions

/-!
# Lengths at the generic points of the codimension-three subvarieties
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

open scoped ENat

def mult (P : Ideal R) [P.IsPrime] (I : Ideal R) : ℕ∞ :=
  Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P)))

variable (P : Ideal R) [P.IsPrime]

theorem mult_split (I : Ideal R) (x : R) :
    mult P I = mult P (residual I x) + mult P (cut I x) := by
  let T := Localization.AtPrime P
  let f := algebraMap R T
  unfold mult
  rw [len_split (I.map f) (f x),loc_residual P.primeCompl T,cut,cut,Ideal.map_sup,
    Ideal.map_span,Set.image_singleton]

theorem mult_off {I : Ideal R} (h : ¬ I ≤ P) : mult P I = 0 := by
  obtain ⟨x,hx,hxp⟩ := IsConcreteLE.not_le_iff_exists.mp h
  let T := Localization.AtPrime P
  let f := algebraMap R T
  have hu : IsUnit (f x) := IsLocalization.map_units T (⟨x,hxp⟩ : P.primeCompl)
  have he : I.map f = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f hx) hu
  exact Module.length_eq_zero_iff.mpr (Ideal.Quotient.subsingleton_iff.mpr he)

theorem mult_self : mult P P = 1 := by
  apply Module.length_eq_one_iff.mpr
  rw [isSimpleModule_iff_isCoatom,← Ideal.isMaximal_def]
  infer_instance

end
end PhaseTwo.ManuscriptChow
