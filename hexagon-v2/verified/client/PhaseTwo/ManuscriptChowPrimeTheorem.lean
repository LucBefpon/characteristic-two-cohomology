import PhaseTwo.ManuscriptChowPrimeUnique
import PhaseTwo.ManuscriptChowAll

/-!
# Lemma 10.4 with codimension-three prime cycles modulo the integral family relations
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

open AffineGroup
open _root_.PhaseTwo.DerivedCover CharTwo.PhaseTwo.AC
variable {k : Type} [Field k] [Algebra k A] {G : AffineGroup k A}
   [IsAlgClosed k] [CharP k 2] [Algebra.FiniteType k A] {T : G.Flag} {d : T.Data}

theorem lemma10_4_prime (hs : Semisimple G) (hc : SimplyConnected G) (h : SmallDiagram d) :
    let E := Imperfect k
    let D := Three (parameter k 0) (parameter k 1)
    let _ : Algebra.FiniteType E (E ⊗[k] A) := Algebra.FiniteType.baseChange E
    let _ : CharP E 2 := charP_of_injective_algebraMap (algebraMap k E).injective 2
    IsDomain D ∧ Rep.InfSmooth E D ∧ Algebra.trdeg E D = 3 ∧
    (∀ (L : Type) [Field L] [Algebra E L] [IsAlgClosed L],
      Nonempty ((L ⊗[E] D) ≃ₐ[L] MvPolynomial (Fin 3) L)) ∧
    PrimeDetected (G.extendField E) D := by
  let := hs.reductive.domain
  let : CharP (Imperfect k) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Imperfect k)).injective 2
  let : Algebra.FiniteType (Imperfect k) (Imperfect k ⊗[k] A) :=
    Algebra.FiniteType.baseChange (Imperfect k)
  let := (hs.reductive.extendField (Imperfect k)).domain
  obtain ⟨_,hi,hs',hd,hg,he⟩ := lemma10_4 hs hc h
  exact ⟨hi,hs',hd,hg,prime_detected
    (fun A _ _ _ => product_le (parameter_ne k 0) (parameter_ne k 1) A) he⟩

end
end PhaseTwo.ManuscriptChow
