import PhaseTwo.ManuscriptPicardRegular
import PhaseTwo.ManuscriptPicardSpringer
import CharTwo.TensorCoefficients

/-!
# Functions descended through the Springer presentation

Transitivity on the generic fiber is imposed on points over algebras
over the function field, retaining the scheme structure of that fiber.
This is all that is needed from birationality of the Springer resolution.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo Algebra.TensorProduct

variable {K A S D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] [CommRing D] [Algebra K D] {p : A →ₐ[K] S}

def GenericConstant (p : A →ₐ[K] S) (s : S) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (g h : S →ₐ[K] T),
    (∀ a, g (p a) = h (p a)) → (∀ a, a ≠ 0 → IsUnit (g (p a))) → g s = h s

def GenericTransitive (p : A →ₐ[K] S) (l r : S →ₐ[K] D) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (g h : S →ₐ[K] T),
    (∀ a, g (p a) = h (p a)) → (∀ a, a ≠ 0 → IsUnit (g (p a))) →
      ∃ j : D →ₐ[K] T, g = j.comp l ∧ h = j.comp r

variable [IsDomain A] [IsDomain S]

theorem GenericConstant.rational (hp : Function.Injective p) {s : S}
    (hs : GenericConstant p s) : Rational p.toRingHom s := by
  let E := FractionRing A
  let L := FractionRing S
  let i := algebraMap S L
  let f := i.comp p.toRingHom
  have hi : Function.Injective i := IsFractionRing.injective S L
  have hf : Function.Injective f := hi.comp hp
  let j : E →+* L := IsFractionRing.lift hf
  let : Algebra E L := j.toAlgebra
  let T := L ⊗[E] L
  let l := (includeLeft : L →ₐ[E] T).toRingHom
  let r := (includeRight : L →ₐ[E] T).toRingHom
  have h (a : A) : l (f a) = r (f a) := by
    have e : algebraMap E L (algebraMap A E a) = f a := IsFractionRing.lift_algebraMap hf a
    rw [← e]
    exact ((includeLeft : L →ₐ[E] T).commutes _).trans
      ((includeRight : L →ₐ[E] T).commutes _).symm
  let : Algebra K T := ((l.comp f).comp (algebraMap K A)).toAlgebra
  let g : S →ₐ[K] T := { l.comp i with
    commutes' := fun c => by
      change l (i (algebraMap K S c)) = l (i (p (algebraMap K A c)))
      rw [p.commutes] }
  let h' : S →ₐ[K] T := { r.comp i with
    commutes' := fun c => by
      change r (i (algebraMap K S c)) = l (f (algebraMap K A c))
      rw [h]
      exact congrArg (fun x => r (i x)) (p.commutes _).symm }
  have e : i s ⊗ₜ[E] (1 : L) = (1 : L) ⊗ₜ[E] i s := hs T g h' h
    (fun a ha => (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hf).mpr ha)).map l)
  obtain ⟨μ,hμ⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero : (1 : L) ≠ 0)
  have hq := congrArg (slice μ) e
  rw [slice_tmul,slice_tmul,hμ,one_smul,Algebra.smul_def,mul_one] at hq
  obtain ⟨b,c,hc,he⟩ := IsFractionRing.div_surjective A (μ (i s))
  have hc' : algebraMap A E c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A E)).mpr (nonZeroDivisors.ne_zero hc)
  have hbc := congrArg j ((div_eq_iff hc').mp he)
  rw [map_mul,show j (μ (i s)) = _ from hq] at hbc
  have e' (a : A) : j (algebraMap A E a) = f a := IsFractionRing.lift_algebraMap hf a
  rw [e',e',mul_comm] at hbc
  exact ⟨b,c,nonZeroDivisors.ne_zero hc,hi (hbc.trans (map_mul i _ _).symm)⟩

variable [IsNoetherianRing A] [IsIntegrallyClosed A]
    {l r : S →ₐ[K] D}

theorem GenericTransitive.descend (hp : Function.Injective p) (hc : Covers p.toRingHom)
    (ht : GenericTransitive p l r) (s : S) (he : l s = r s) : ∃ a, p a = s := by
  apply regular (p := p.toRingHom) hp hc
  refine GenericConstant.rational hp ?_
  intro T _ _ g h hf hu
  obtain ⟨j,rfl,rfl⟩ := ht T g h hf hu
  exact congrArg j he

end PhaseTwo.ManuscriptPicard.Unipotent
