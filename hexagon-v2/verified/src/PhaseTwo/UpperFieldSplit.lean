import PhaseTwo.UpperFieldWeight
import PhaseTwo.MonoidForm

/-! # The split highest-vector algebra over arbitrary fields -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable {L S : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2]
    [Algebra.FiniteType K A] [CommRing S] [Algebra L S]
    {F : (G.extendField L).Flag} {v : H.Hom G.frobeniusTwist}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}

open Lattice AddMonoidAlgebra
variable [IsAlgClosed L] {d : F.Data} (p : Geometric X Y e) (u : Upper v F)
    (a : d.UpperIso p.ordinary)
variable {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}

variable (hs : Matches F σ)
include p u a hs

theorem descend_line (i : d.Λ) : ∃ x : v.invariants X, x.val ≠ 0 ∧ Weight σ X i.val x.val := by
  let y := (model p u a).symm (single i 1)
  have h0 : y.val ≠ 0 := by
    intro hz
    have hy : y = 0 := Subtype.ext hz
    unfold y at hy
    rw [map_eq_zero_iff _ (model p u a).symm.injective,single_eq_zero] at hy
    exact one_ne_zero hy
  obtain ⟨f,hf⟩ : ∃ f, p.scalar.part f y.val ≠ 0 := by
    by_contra! h
    apply h0
    apply p.scalar.part_separates
    intro f
    rw [h,map_zero]
  have hy : y.val ∈ HeightField.extendSpace p.scalar (v.invariants X).toSubmodule := by
    rw [invariant_spaces p.scalar p.coaction v]
    exact y.property
  refine ⟨⟨p.scalar.part f y.val,(HeightField.mem_extendSpace p.scalar _ _).mp hy f⟩,hf,?_⟩
  apply eigen_part p.scalar (HeightKernel.along_scalar p.scalar p.coaction σ) _ f
  apply (weight_model p u a hs y i.val).mpr
  intro j hj
  rw [show model p u a y = _ from (model p u a).apply_symm_apply _,coeff_single]
  exact Finsupp.single_eq_of_ne (fun he => hj (congrArg Subtype.val he))

theorem ground_monomial (i : d.Λ) :
    ∃ x : v.invariants X, ∃ c : L, c ≠ 0 ∧ form p u a x = single i c := by
  obtain ⟨x,h0,hx⟩ := descend_line p u a hs i
  have hw := (weight_form p u a hs x i.val).mp hx
  have he : form p u a x = single i ((form p u a x).coeff i) := by
    ext j
    rw [coeff_single]
    by_cases h : j = i
    · subst j
      rw [Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne h,hw j (fun e => h (Subtype.ext e))]
  refine ⟨x,_,?_,he⟩
  intro hz
  rw [hz,single_zero] at he
  exact h0 (congrArg Subtype.val ((form_extends p u a).injective
    (he.trans (map_zero _).symm)))

theorem split :
    ∃ f : v.invariants X ≃ₐ[K] AddMonoidAlgebra K d.Λ,
      (∀ x i, (f x).coeff i = 0 ↔ (form p u a x).coeff i = 0) ∧
      ∀ (b : F.P) (x : v.invariants X),
        Weight σ X b x.val ↔ ∀ i : d.Λ, i.val ≠ b → (f x).coeff i = 0 := by
  obtain ⟨f,hf⟩ := MonoidForm.split (form_extends p u a) (ground_monomial p u a hs)
  refine ⟨f,hf,fun b x => ?_⟩
  simp only [weight_form p u a hs,hf]

end PhaseTwo.UpperField
