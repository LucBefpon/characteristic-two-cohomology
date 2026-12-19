import CharTwo.DegreePolynomial
import CharTwo.LocalAffineDimension

/-!
# The square degree of an affine domain

Frobenius commutes with every inclusion in characteristic two.
Multiplicativity and cancellation make its degree constant in a
finite extension. Noether normalization then computes it for the
function field of every integral affine variety under consideration.
-/
namespace CharTwo.Degree
noncomputable section
open Jacobson
set_option autoImplicit false

open MvPolynomial

theorem frobenius_finite {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [CharP R 2] [CharP S 2] (f : R →+* S) (hf : Function.Injective f) (h : f.Finite) :
    degree (frobenius S 2) (frobenius_inj _ _) =
      degree (frobenius R 2) (frobenius_inj _ _) := by
  apply Nat.eq_of_mul_eq_mul_left (degree_pos f hf h)
  rw [degree_comp,mul_comm,degree_comp]
  apply degree_congr
  intro x
  exact (map_pow f x 2).symm

variable (K : Type) [Field K] [IsAlgClosed K] [CharP K 2]
    {B : Type} [CommRing B] [IsDomain B] [Algebra K B] [h : Algebra.FiniteType K B]
    [CharP B 2] {D : ℕ}

include K h

theorem frobenius_degree (hd : ringKrullDim B = D) :
    degree (frobenius B 2) (frobenius_inj _ _) = 2^D := by
  obtain ⟨s,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
  rw [aeval_unique f] at hf
  obtain ⟨I,t,w,_,hi,hfin⟩ :=
    Vertex.Normalize.normalize (f ∘ X) (⊤ : Submodule K B) (fun _ => trivial) hf
  obtain ⟨M,hM⟩ := Ideal.exists_maximal B
  have hm := (Local.finite_point_dim (aeval (R := K) w).toRingHom hi hfin M).2
  rw [hd,Nat.card_eq_fintype_card] at hm
  have he : D = Fintype.card I := by exact_mod_cast hm
  let : CharP (MvPolynomial I K) 2 := charP_of_injective_ringHom (C_injective I K) _
  rw [frobenius_finite (aeval (R := K) w).toRingHom hi hfin,rational_degree,he]

theorem frobenius_rank (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L]
    [CharP L 2] (hd : ringKrullDim B = D) : rank (frobenius L 2) = 2^D := by
  rw [← frobenius_degree K hd,degree_eq_rank]
  apply rank_fraction (frobenius B 2) (frobenius L 2)
  exact fun x => (map_pow (algebraMap B L) x 2).symm

end
end CharTwo.Degree

#print axioms CharTwo.Degree.frobenius_degree
#print axioms CharTwo.Degree.frobenius_rank
