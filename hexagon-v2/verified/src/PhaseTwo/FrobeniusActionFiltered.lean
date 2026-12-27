import PhaseTwo.FrobeniusActionConvert

/-! # Naturality of the conversion with respect to filtered algebra homomorphisms -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable {J : Increasing K R} {P : Increasing K (Untwist K R)}
    {J' : Increasing K S} {P' : Increasing K (Untwist K S)}
    (h : ∀ m, P.space m = Untwist.sub (J.space m))
    (h' : ∀ m, P'.space m = Untwist.sub (J'.space m))
    {f : R →ₐ[K] S}

include h h'
theorem preserves_forward (hf : J.Preserves J' f) :
    P.Preserves P' (Untwist.forward f) := by
  intro m x hx
  rw [h] at hx
  rw [h']
  exact hf m (Untwist.val x) hx

theorem grEquiv_natural (hf : J.Preserves J' f)
    (hp : P.Preserves P' (Untwist.forward f)) (z : Untwist K J.Gr) :
    grEquiv h' (Untwist.forward hf.grMap z) = hp.grMap (grEquiv h z) := by
  obtain ⟨z,rfl⟩ := (Untwist.of K J.Gr).surjective z
  induction z using J.induction with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | hom m x =>
    rw [Untwist.forward_apply,Untwist.val_of,hf.grMap_term,grEquiv_term,grEquiv_term,hp.grMap_term]
    rfl

end PhaseTwo.FrobeniusAction
