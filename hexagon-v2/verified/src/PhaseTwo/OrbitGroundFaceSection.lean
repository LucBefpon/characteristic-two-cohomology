import PhaseTwo.OrbitGroundFaceProduct
import PhaseTwo.GaloisCommutantEquiv

/-! # Multiplicative section and uniqueness in the commutant -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
variable [FiniteDimensional K E] [IsGalois K E]
open scoped Classical
namespace Cut
variable (h : Cut s f P)


variable [Add I]
    (hm : s.Multiplicative) (hp : ∀ i ∈ P, ∀ j ∈ P, i+j ∈ P)
    (ho : ∀ i ∉ P, s.pr i 1 = 0) (hf : Function.Surjective f)

def projectAlg (h : Cut s f P) (hm : s.Multiplicative) (hp : ∀ i ∈ P, ∀ j ∈ P, i+j ∈ P)
    (ho : ∀ i ∉ P, s.pr i 1 = 0) : R →ₐ[K] R where
  toFun := s.select (active s P)
  map_add' := map_add _
  map_zero' := map_zero _
  map_mul' := h.select_mul hm hp
  map_one' := h.select_one ho
  commutes' k := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,h.select_one ho]

include h hm hp ho hf in
theorem section_exists : ∃ v : S →ₐ[K] R,
    Function.RightInverse v f ∧ ∀ x, v (f x) = s.select (active s P) x := by
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker (h.projectAlg hm hp ho).toRingHom :=
    fun x hx => (h.zero_iff x).mp hx
  let v := AlgHom.liftOfSurjective f hf (h.projectAlg hm hp ho) hk
  have he (x : R) : v (f x) = s.select (active s P) x :=
    AlgHom.liftOfSurjective_apply f hf (h.projectAlg hm hp ho) hk x
  refine ⟨v,fun z => ?_,he⟩
  obtain ⟨x,rfl⟩ := hf z
  rw [he,h.fix]

end Cut

omit [FiniteDimensional K E] in
theorem section_unique {C : Subalgebra K (Module.End K R)}
    (hC : s.Commutant C) {v w : S →ₗ[K] R}
    (hv : Function.RightInverse v f) (hw : Function.RightInverse w f)
    (hu : v.comp f.toLinearMap ∈ C) (ht : w.comp f.toLinearMap ∈ C) : v = w := by
  apply LinearMap.ext
  intro x
  have he := LinearMap.congr_fun (s.commutant_commutes hC hu ht) (v x)
  change v (f (w (f (v x)))) = w (f (v (f (v x)))) at he
  rwa [hv,hw,hv] at he

end
end PhaseTwo.OrbitGroundFace
