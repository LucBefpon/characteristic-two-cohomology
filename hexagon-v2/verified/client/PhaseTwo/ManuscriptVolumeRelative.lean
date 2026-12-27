import PhaseTwo.ManuscriptVolumeWeight

/-!
# A homogeneous generator of the full relative dual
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
variable {B R k : Type} [CommRing B] [CommRing R] [Algebra B R] [Field k]
    [Algebra k B] [Algebra k R] [IsScalarTower k B R]
    {α : R →ₐ[k] R} {β : B ≃ₐ[k] B}
    {J : (ι → R) → R} {x : ι → R} {t : R →ₗ[B] B}

variable [Fintype ι] [IsDomain B] [IsDomain R] [IsIntegrallyClosed B]
    [CharP R 2] [Infinite k]

def Covariant (k : Type) [Field k] [Algebra k B] [Algebra k R]
    (t : R →ₗ[B] B) (x : ι → R) (w : R) : Prop :=
  ∀ (α : R →ₐ[k] R) (β : B ≃ₐ[k] B), Compatible α β → ∀ p l c : k,
    (∀ i, α (x i) = p • x i) → α w = l • w → c*l = p ^ Fintype.card ι →
    ∀ a : R, t (α a) = c • β (t a)

theorem relative (h : Jacobian B J) (hi : Function.Injective (algebraMap B R))
    (hd : Degree.degree (algebraMap B R) hi = 2 ^ Fintype.card ι) (hm : AffineIn k J)
    (hc : Covered (FractionRing R) J) (hs : Squares B R) (hx : J x ≠ 0) :
    ∃ t : R →ₗ[B] B, Perfect t ∧ Covariant k t x (J x) := by
  let E := FractionRing R
  let L := FractionRing B
  let h₂ : IsScalarTower B R E := inferInstance
  let h₃ : Algebra L E := (Degree.fieldMap (algebraMap B R) hi).toAlgebra
  let h₄ : IsScalarTower B L E := IsScalarTower.of_algebraMap_eq fun a =>
    (IsScalarTower.algebraMap_apply B R E a).trans (Degree.fieldMap_apply (algebraMap B R) hi a).symm
  change finrank L E = _ at hd
  obtain ⟨t,hp,f,he⟩ := jacobian_perfect h hd hm hc hs hx
  refine ⟨t,hp,fun α β ha p l c hu hv he' a => ?_⟩
  obtain ⟨g,hg⟩ := ha.compare t c
  have hh : g = 0 := determine f hs hx g (fun I => (hg _).mpr
    (scales_on_test hs hx he ha hu hv he' I))
  exact (hg a).mp (DFunLike.congr_fun hh _)

end
end PhaseTwo.ManuscriptVolume
