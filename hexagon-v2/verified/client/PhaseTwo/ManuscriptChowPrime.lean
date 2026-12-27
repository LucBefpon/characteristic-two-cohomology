import PhaseTwo.ManuscriptChowHeight

/-!
# A component of maximal dimension avoiding all regular elements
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

open Algebra
variable [Algebra F A] [Algebra F B]

open Cardinal
open scoped nonZeroDivisors

def regImage [IsDomain B] (j : B →ₐ[F] A) : Submonoid A where
  carrier := {x | ∃ b : B, b ≠ 0 ∧ ∃ u ∈ A⁰, j b * u = x}
  one_mem' := ⟨1,one_ne_zero,1,one_mem _,by simp⟩
  mul_mem' := by
    rintro x y ⟨b,hb,u,hu,rfl⟩ ⟨c,hc,v,hv,rfl⟩
    exact ⟨b*c,mul_ne_zero hb hc,u*v,mul_mem hu hv,by rw [map_mul,mul_mul_mul_comm]⟩

theorem avoid [IsDomain B] (j : B →ₐ[F] A) (hj : Function.Injective j) :
    ∃ P : Ideal A, P.IsPrime ∧ (∀ x ∈ A⁰, x ∉ P) ∧ trdeg F B ≤ trdeg F (A ⧸ P) := by
  have hh : Disjoint (↑(⊥ : Ideal A) : Set A) (↑(regImage j) : Set A) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨b,hb,u,hu,rfl⟩
    exact hb ((map_eq_zero_iff j hj).mp (hu.2 _ (Ideal.mem_bot.mp hx)))
  obtain ⟨P,hP,_,hp⟩ := Ideal.exists_le_prime_disjoint _ _ hh
  let q := Ideal.Quotient.mkₐ F P
  have hi : Function.Injective (q.comp j) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show Ideal.Quotient.mk P (j x) = 0 from hx)) ⟨x,hn,1,one_mem _,mul_one _⟩
  exact ⟨P,hP,fun x hx hx' => Set.disjoint_left.mp hp hx'
    ⟨1,one_ne_zero,x,hx,by simp⟩,trdeg_le_of_injective _ hi⟩

theorem top_component (F : Type) [Field F] [Algebra F A] [Algebra.FiniteType F A] [Nontrivial A] :
    ∃ P : Ideal A, P.IsPrime ∧ (∀ x ∈ A⁰, x ∉ P) ∧ trdeg F A ≤ trdeg F (A ⧸ P) := by
  have hn : Nonempty {s : Set A // AlgebraicIndepOn F _root_.id s} :=
    ⟨∅,algebraicIndependent_empty_type⟩
  have ht : trdeg F A < ℵ₀ := trdeg_lt_aleph0_of_finiteType
  unfold trdeg at ht
  obtain ⟨⟨s,hs⟩,he⟩ := exists_eq_ciSup_of_not_isSuccLimit bddAbove_of_small
    (not_isSuccLimit_of_lt_aleph0 ht)
  let v : s → A := fun x => x.val
  obtain ⟨P,hP,hp,h⟩ := avoid (MvPolynomial.aeval (R := F) v) hs
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id] at h
  exact ⟨P,hP,hp,he.ge.trans h⟩

end
end PhaseTwo.ManuscriptChow
