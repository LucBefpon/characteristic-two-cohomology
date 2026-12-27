import PhaseTwo.ManuscriptVolumeJacobian

/-!
# The atlas of invertible differential frames
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    [IsDomain B] [IsDomain R] [Algebra R E] [IsFractionRing R E]
    [Algebra B K] [IsFractionRing B K] [Algebra B E] [IsScalarTower B R E]
    [IsScalarTower B K E]

variable {J : (ι → R) → R} [Fintype ι] [CharP R 2]

theorem Jacobian.frames (h : Jacobian B J) (hd : finrank K E = 2 ^ Fintype.card ι) :
    Nonempty (Frames K E J) := by
  choose d hp hr using h.coordinate (K := K) (E := E)
  have hn (x : ι → R) (hx : J x ≠ 0) : algebraMap R E (J x) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hx
  refine ⟨⟨hd,d,fun x hx => ⟨hp x,?_,?_⟩,fun x hx i r => ?_⟩⟩
  · intro i
    rw [Function.comp_apply,hr,Function.update_eq_self,inv_mul_cancel₀ (hn x hx)]
  · intro i j hne
    rw [Function.comp_apply,hr,h.repeat' _ i j hne,map_zero,mul_zero]
  rw [hr,mul_inv_cancel_left₀ (hn x hx)]

theorem jacobian_perfect [IsIntegrallyClosed B] {k : Type} [Field k]
    [Infinite k] [Algebra k R] {x : ι → R} (h : Jacobian B J)
    (hd : finrank K E = 2 ^ Fintype.card ι) (hm : AffineIn k J)
    (hc : Covered E J) (hs : Squares B R) (hx : J x ≠ 0) :
    ∃ t : R →ₗ[B] B, Perfect t ∧
      ∃ f : Frames K E J, ∀ a, algebraMap B E (t a) = f.localTrace x (algebraMap R E a) := by
  let := fraction_charP R E
  obtain ⟨f⟩ := h.frames hd
  obtain ⟨t,hp,he⟩ := f.perfect hm hc hs hx
  exact ⟨t,hp,f,he⟩

end
end PhaseTwo.ManuscriptVolume
