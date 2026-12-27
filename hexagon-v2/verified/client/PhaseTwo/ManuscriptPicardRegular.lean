import PhaseTwo.ManuscriptPicardTransition

/-!
# Testing regularity after a surjective morphism

A rational function on a normal affine variety which is regular upstairs
is regular downstairs. The proof maximizes a denominator ideal. Surjectivity
makes this prime ideal stable under multiplication by the function, so
the determinant trick gives integrality.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {R A : Type} [CommRing R] [CommRing A] (p : R →+* A)

def Covers : Prop :=
  ∀ P : Ideal R, P.IsPrime → ∃ Q : Ideal A, Q.IsPrime ∧ Q.comap p = P

def Rational (a : A) : Prop := ∃ b c, c ≠ 0 ∧ p b = p c * a

def denominators (a : A) : Ideal R where
  carrier := {r | ∃ s, p s = p r * a}
  zero_mem' := ⟨0,by rw [map_zero,zero_mul]⟩
  add_mem' := by
    rintro r t ⟨s,hs⟩ ⟨u,hu⟩
    exact ⟨s+u,by rw [map_add,hs,hu,map_add,add_mul]⟩
  smul_mem' := by
    rintro r t ⟨s,hs⟩
    exact ⟨r*s,by rw [smul_eq_mul,map_mul,hs,map_mul,mul_assoc]⟩

variable {p} [IsDomain A] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

theorem regular (hp : Function.Injective p) (hs : Covers p) {a : A}
    (ha : Rational p a) : ∃ t, p t = a := by
  by_contra h
  let Bad (a : A) := Rational p a ∧ ¬ ∃ t, p t = a
  let : WellFoundedGT (Ideal R) := IsNoetherian.wf (inferInstance : IsNoetherian R R)
  obtain ⟨u,⟨⟨b,c,hc,hb⟩,hu⟩,hm⟩ :=
    exists_maximalFor_of_wellFoundedGT Bad (denominators p) ⟨a,ha,h⟩
  let P := denominators p u
  have hP : P.IsPrime := by
    refine ⟨fun ht => hu ?_,?_⟩
    · have h1 : (1 : R) ∈ P := by rw [ht]; trivial
      obtain ⟨s,he⟩ := h1
      exact ⟨s,by rwa [map_one,one_mul] at he⟩
    intro r t hrt
    by_cases ht : t ∈ P
    · exact Or.inr ht
    have hv : Bad (p t * u) := by
      exact ⟨⟨b*t,c,hc,by rw [map_mul,hb,mul_assoc,mul_comm u]⟩,ht⟩
    have hle : P ≤ denominators p (p t * u) := by
      rintro x ⟨s,he⟩
      exact ⟨s*t,by rw [map_mul,he,mul_assoc,mul_comm u]⟩
    obtain ⟨s,he⟩ := hrt
    exact Or.inl (hm hv hle ⟨s,by rwa [map_mul,mul_assoc] at he⟩)
  obtain ⟨Q,_,hQ⟩ := hs P hP
  let L := FractionRing R
  let f := algebraMap R L
  let z := f b / f c
  have hc' : f c ≠ 0 := fun h₀ => hc (IsFractionRing.injective R L (h₀.trans (map_zero _).symm))
  let N := Submodule.map (Algebra.linearMap R L) P
  have hN : N ≠ ⊥ := by
    have hcN : f c ∈ N := ⟨c,⟨b,hb⟩,rfl⟩
    exact fun h₀ => hc' (h₀ ▸ hcN : f c ∈ (⊥ : Submodule R L))
  have hi : IsIntegral R z := by
    refine isIntegral_of_smul_mem_submodule N hN
      ((IsNoetherian.noetherian P).map _) z ?_
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨s,he⟩ := (show ∃ s, p s = p r * u from hr)
    have hsc : s*c = b*r := hp (by rw [map_mul,he,map_mul,hb]; ring)
    have hsp : s ∈ P := by
      rw [← hQ] at hr ⊢
      change p s ∈ Q
      rw [he]
      exact Q.mul_mem_right _ hr
    refine ⟨s,hsp,?_⟩
    change f s = f b / f c * f r
    rw [div_mul_eq_mul_div,eq_div_iff hc',← map_mul,← map_mul,hsc]
  obtain ⟨t,ht⟩ := (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed R) hi
  have htc : t*c = b := by
    apply IsFractionRing.injective R L
    rw [map_mul,ht]
    exact div_mul_cancel₀ _ hc'
  apply hu
  refine ⟨t,?_⟩
  have hq : p c * (p t - u) = 0 := by
    rw [mul_sub,mul_comm (p c),← map_mul,htc,hb,sub_self]
  have hcancel : p t - u = 0 := by
    by_contra hne
    exact absurd hq (mul_ne_zero (fun h0 => hc (hp (h0.trans (map_zero _).symm))) hne)
  exact sub_eq_zero.mp hcancel

end PhaseTwo.ManuscriptPicard.Unipotent
