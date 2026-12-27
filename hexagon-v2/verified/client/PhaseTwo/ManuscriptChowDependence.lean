import PhaseTwo.ManuscriptChowIsolated

/-!
# One polynomial relation in a neighborhood of each fiber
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

open Polynomial

def localSystem [IsDomain B] (d : A) (j : B →ₐ[F] A) : Submonoid A where
  carrier := {x | ∃ b : B, b ≠ 0 ∧ ∃ u, (1 - d*u)*j b = x}
  one_mem' := ⟨1,one_ne_zero,0,by simp⟩
  mul_mem' := by
    rintro x y ⟨b,hb,u,rfl⟩ ⟨c,hc,v,rfl⟩
    exact ⟨b*c,mul_ne_zero hb hc,u+v-d*u*v,by rw [map_mul]; ring⟩

theorem FiniteAt.depend [Algebra.FiniteType F A] [IsDomain B] {d : A}
    (h : FiniteAt F d) (j : B →ₐ[F] A) (hd : 1 < trdeg F B) :
    ∃ b, b ≠ 0 ∧ j b ∈ near d := by
  by_contra hn
  have hh : Disjoint (↑(⊥ : Ideal A) : Set A) (↑(localSystem d j) : Set A) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨b,hb,u,rfl⟩
    refine hn ⟨b,hb,u,?_⟩
    have hz := Ideal.mem_bot.mp hx
    rwa [sub_mul,one_mul,sub_eq_zero] at hz
  obtain ⟨P,hP,_,hp⟩ := Ideal.exists_le_prime_disjoint _ _ hh
  let q := Ideal.Quotient.mkₐ F P
  have hi : Function.Injective (q.comp j) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hn'
    exact Set.disjoint_left.mp hp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show Ideal.Quotient.mk P (j x) = 0 from hx)) ⟨x,hn',0,by simp⟩
  have hu : ¬IsUnit (q d) := by
    intro he
    obtain ⟨x,hx⟩ := he.exists_right_inv
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective F P x
    have hz : q (1-d*z) = 0 := by rw [map_sub,map_one,map_mul,hx,sub_self]
    exact Set.disjoint_left.mp hp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show Ideal.Quotient.mk P (1-d*z) = 0 from hz)) ⟨1,one_ne_zero,z,by simp⟩
  exact hd.not_ge ((trdeg_le_of_injective _ hi).trans
    (FiniteAt.dim (F := F) (h.quot q (Ideal.Quotient.mkₐ_surjective _ _)) hu))

theorem local_relation [Algebra.FiniteType F A] [Algebra F[X] A] [IsScalarTower F F[X] A]
    {d : A} (h : FiniteAt F d) (x : A) :
    ∃ p : Polynomial F[X], p ≠ 0 ∧ aeval x p ∈ near d := by
  apply h.depend ((aeval (R := F[X]) x).restrictScalars F)
  rw [← trdeg_add_eq F F[X] (A := Polynomial F[X]),
    Polynomial.trdeg_of_isDomain,Polynomial.trdeg_of_isDomain]
  exact_mod_cast (show (1 : ℕ) < 1+1 by decide)

end
end PhaseTwo.ManuscriptChow
