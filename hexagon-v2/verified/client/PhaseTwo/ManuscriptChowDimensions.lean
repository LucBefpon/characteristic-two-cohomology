import PhaseTwo.ManuscriptChowPrime
import PhaseTwo.ManuscriptChowGeneric
import PhaseTwo.ManuscriptChowDescent

/-!
# A proper quotient of an affine domain drops dimension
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

theorem dimension_drop [Algebra.FiniteType F A] [Nontrivial A] [IsDomain R] (q : R →ₐ[F] A)
    (hq : Function.Surjective q) (hn : ¬ Function.Injective q) :
    trdeg F A < trdeg F R := by
  by_contra! h
  have hne : Nonempty {s : Set A // AlgebraicIndepOn F _root_.id s} :=
    ⟨∅,algebraicIndependent_empty_type⟩
  have ht : trdeg F A < ℵ₀ := trdeg_lt_aleph0_of_finiteType
  unfold trdeg at ht
  obtain ⟨⟨s,hs⟩,he⟩ := exists_eq_ciSup_of_not_isSuccLimit bddAbove_of_small
    (not_isSuccLimit_of_lt_aleph0 ht)
  have hcard : #s = trdeg F A := he
  let : Finite s := lt_aleph0_iff_finite.mp (hcard.trans_lt trdeg_lt_aleph0_of_finiteType)
  choose v hv using fun x : s => hq x.val
  let i := MvPolynomial.aeval (R := F) v
  have hi : Function.Injective (q.comp i) := by
    have hf : q.comp i = MvPolynomial.aeval (R := F) (fun x : s => x.val) := by
      apply MvPolynomial.algHom_ext
      intro x
      rw [AlgHom.comp_apply,show i = MvPolynomial.aeval v from rfl,
        MvPolynomial.aeval_X,MvPolynomial.aeval_X,hv]
    rw [hf]
    exact hs
  let := i.toAlgebra
  let : IsScalarTower F (MvPolynomial s F) R :=
    IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  have hle : trdeg F R ≤ trdeg F (MvPolynomial s F) := by
    rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,hcard]
    exact h
  let ha : Algebra.IsAlgebraic (MvPolynomial s F) R := generic_algebraic hle
  apply hn
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra ne
  obtain ⟨r,hr,y,hy⟩ := (ha.1 x).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
  apply hr
  apply hi
  change q (algebraMap (MvPolynomial s F) R r) = _
  rw [hy,map_mul,hx,zero_mul,map_zero]

end
end PhaseTwo.ManuscriptChow
