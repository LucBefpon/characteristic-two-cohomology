import PhaseTwo.ManuscriptPicardAction
import PhaseTwo.DerivedCoverSchemeKernel

/-!
# Identity component of a finite affine group

For an Artin algebra the descending powers of the augmentation ideal
stabilize. Their intersection cuts out the entire local factor at the
identity. An algebra-valued point belongs to this factor exactly when
every specialization to a field is the identity.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B R T D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [CommRing D] [Algebra K D]
    {N : AffineGroup K B}

theorem geometric_nilpotent {a : A}
    (h : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (j : A →ₐ[K] L), j a = 0) :
    IsNilpotent a := by
  rw [← mem_nilradical,nilradical_eq_sInf,Ideal.mem_sInf]
  intro P hp
  let : P.IsPrime := hp
  let E := FractionRing (A ⧸ P)
  let L := AlgebraicClosure E
  let i := (algebraMap E L).comp (algebraMap (A ⧸ P) E)
  have hi : Function.Injective i :=
    (algebraMap E L).injective.comp (IsFractionRing.injective (A ⧸ P) E)
  let r := i.comp (Ideal.Quotient.mk P)
  let : Algebra K L := (r.comp (algebraMap K A)).toAlgebra
  let j : A →ₐ[K] L := { __ := r, commutes' _ := rfl }
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hi ((h L j).trans (map_zero _).symm))

theorem geometric_ext [IsReduced A] {a b : A}
    (h : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (j : A →ₐ[K] L), j a = j b) :
    a = b := by
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  exact geometric_nilpotent (K := K) (fun L _ _ _ j => by rw [map_sub,h L j,sub_self])

namespace Identity

def localPoints (N : AffineGroup K B) (T : Type) [CommRing T] [Algebra K T] :
    Subgroup (N.Point T) where
  carrier := {z | ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (j : T →ₐ[K] L), Point.extend j z = 1}
  one_mem' := fun _ _ _ _ j => map_one _
  mul_mem' := fun {_ _} hx hy L _ _ _ j => by rw [map_mul,hx L j,hy L j,one_mul]
  inv_mem' := fun {_} hx L _ _ _ j => by rw [map_inv,hx L j,inv_one]

theorem local_iff (z : N.Point T) :
    z ∈ localPoints N T ↔ ∀ b ∈ N.m, IsNilpotent (z.eval b) := by
  constructor
  · intro h b hb
    apply geometric_nilpotent (K := K)
    intro L _ _ _ j
    change (Point.extend j z).eval b = 0
    rw [h L j,Point.one_eval,(N.mem_m b).mp hb,map_zero]
  intro h L _ _ _ j
  apply Point.ext
  apply AlgHom.ext
  intro b
  have hm : b - algebraMap K B (N.ε b) ∈ N.m := by
    rw [N.mem_m,map_sub,N.ε.commutes,Algebra.algebraMap_self_apply,sub_self]
  have he := ((h _ hm).map j).eq_zero
  rw [map_sub,map_sub,z.eval.commutes,j.commutes,sub_eq_zero] at he
  rw [Point.extend_eval,Point.one_eval,he]

def ideal (N : AffineGroup K B) : Ideal B := ⨅ n : ℕ, N.m^n

variable [Module.Finite K B]

theorem stable (N : AffineGroup K B) : ∃ n : ℕ, N.m^n = ideal N := by
  let : IsArtinianRing B := isArtinian_of_tower K inferInstance
  let t : ℕ →o (Ideal B)ᵒᵈ := ⟨fun n => N.m^n,fun _ _ h => Ideal.pow_le_pow_right h⟩
  obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes t
  refine ⟨n,le_antisymm (le_iInf fun m => ?_) (iInf_le _ _)⟩
  rcases le_total m n with h|h
  · exact Ideal.pow_le_pow_right h
  exact (show N.m^n = N.m^m from hn m h).le

theorem test (z : N.Point T) :
    z ∈ localPoints N T ↔ ideal N ≤ RingHom.ker z.eval.toRingHom := by
  let : IsNoetherianRing B := IsNoetherianRing.of_finite K B
  let P := RingHom.ker z.eval.toRingHom
  rw [local_iff]
  constructor
  · intro h
    have he : N.m ≤ P.radical := by
      intro b hb
      obtain ⟨n,hn⟩ := h b hb
      exact ⟨n,show z.eval (b^n) = 0 by rw [map_pow,hn]⟩
    obtain ⟨n,hn⟩ := P.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
    exact (iInf_le (fun n : ℕ => N.m^n) n).trans ((pow_le_pow_left' he n).trans hn)
  intro h b hb
  obtain ⟨n,hn⟩ := stable N
  refine ⟨n,?_⟩
  rw [← map_pow]
  exact h (hn ▸ Ideal.pow_mem_pow hb n)

def equations (N : AffineGroup K B) : N.SubgroupEquations where
  ideal := ideal N
  points := localPoints N
  test _ _ _ := test

theorem local_image (z : (equations N).scheme.Point T) :
    (equations N).incl.point z ∈ localPoints N T := by
  change _ ∈ (equations N).points T
  rw [← (equations N).range]
  exact ⟨z,rfl⟩

/-- The defining ideal is idempotent, and its closed set is precisely
the augmentation point. Thus this is the open and closed local factor
at the identity, including its nilpotents. -/
theorem component (N : AffineGroup K B) :
    (∃ e : B, e*e = e ∧ ideal N = Ideal.span {e}) ∧ (ideal N).radical = N.m := by
  let : IsNoetherianRing B := IsNoetherianRing.of_finite K B
  obtain ⟨n,hn⟩ := stable N
  have hi : ideal N ≤ ideal N * ideal N := by
    rw [← hn,← pow_add,hn]
    exact iInf_le (fun k : ℕ => N.m^k) _
  obtain ⟨e,he,he'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    (ideal N) (ideal N) (IsNoetherian.noetherian _) (by rw [smul_eq_mul]; exact hi)
  simp only [smul_eq_mul] at he'
  refine ⟨⟨e,he' e he,le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr he)⟩,
    le_antisymm ?_ ?_⟩
  · intro b hb
    exact Ideal.mem_span_singleton.mpr ⟨b,(he' b hb).symm⟩
  · rintro b ⟨k,hk⟩
    have h₁ : ideal N ≤ N.m := by
      exact (iInf_le (fun k : ℕ => N.m^k) 1).trans (pow_one _).le
    have he : N.ε (b^k) = 0 := h₁ hk
    rw [map_pow] at he
    exact (N.mem_m _).mpr (IsNilpotent.eq_zero ⟨k,he⟩)
  intro b hb
  exact ⟨n,hn ▸ Ideal.pow_mem_pow hb n⟩

end Identity
end PhaseTwo.ManuscriptPicard.Unipotent
