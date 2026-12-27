import PhaseTwo.UpperFieldPresentation

/-! # Diagonal torus coaction on every element of the monoid presentation -/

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
variable {L : Type} [Field L] [Algebra K L] [CharP K 2]
    {F : (G.extendField L).Flag} {v : H.Hom G.frobeniusTwist}
    {d : F.Data} {X : G.frobeniusTwist.AlgebraAction R}
    {J : Increasing K R} {D Z : ℕ → Submodule K R}
    {r : Presentation v d X J D Z} (s : Split r)
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist} (hs : Matches F σ)
open AddMonoidAlgebra

def Split.image : AddMonoidAlgebra K d.Λ →ₐ[K] R :=
  (v.invariants X).val.comp s.equiv.symm.toAlgHom

include hs

theorem Split.image_single (i : d.Λ) (c : K) :
    Weight σ X i.val (s.image (single i c)) := by
  apply (s.weight hs (s.equiv.symm (single i c)) i.val).mpr
  intro j hj
  rw [AlgEquiv.apply_symm_apply,coeff_single]
  exact Finsupp.single_eq_of_ne (fun he : j = i => hj (congrArg Subtype.val he))

theorem Split.diagonal (x : AddMonoidAlgebra K d.Λ) :
    (X.alongHom σ).ρ (s.image x) =
      x.coeff.sum fun i c => s.image (single i c) ⊗ₜ[K] single i.val (1:K) := by
  conv_lhs => rw [← x.sum_coeff_single]
  rw [Finsupp.sum,Finsupp.sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => s.image_single hs i _

theorem Split.on_algebras (x : AddMonoidAlgebra K d.Λ)
    {S : Type} [CommRing S] [Algebra K S] (p : R →ₐ[K] S) (t : Fin F.rank → Sˣ) :
    X.point p (σ.point ⟨SplitMap.eval K t⟩) (s.image x) =
      x.coeff.sum fun i c => p (s.image (single i c)) * ((∏ j, t j ^ i.val j : Sˣ) : S) := by
  conv_lhs => rw [← x.sum_coeff_single]
  rw [Finsupp.sum,Finsupp.sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => (weight_test _ _ _ _).mp (s.image_single hs i _) S p t

end PhaseTwo.UpperField
