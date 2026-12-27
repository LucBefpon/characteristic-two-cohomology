import PhaseTwo.OrbitGroundFaceCut
import PhaseTwo.GaloisBlockGrade

/-! # The selected-orbit projector has exactly the restriction kernel -/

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


include h

theorem read_select (i : I) (x : R) :
    s.pr i ((1:E) ⊗ₜ[K] s.select (active s P) x) =
      if i ∈ P then s.pr i ((1:E) ⊗ₜ[K] x) else 0 := by
  have e := LinearMap.congr_fun (s.select_pr (active s P) i) ((1:E) ⊗ₜ[K] x)
  rw [LinearMap.comp_apply,LinearMap.baseChange_tmul,h.active_index] at e
  rw [e]
  split <;> rfl

theorem zero_iff (x : R) : f x = 0 ↔ s.select (active s P) x = 0 := by
  have he : f x = 0 ↔ ∀ i ∈ P, s.pr i ((1:E) ⊗ₜ[K] x) = 0 := by
    rw [← h _,extendMap_tmul]
    exact ⟨fun hz => by rw [hz,TensorProduct.tmul_zero],fun hz =>
      GaloisProjection.one_injective E (K := K)
        (show (1 : E) ⊗ₜ[K] f x = (1:E) ⊗ₜ[K] (0:S) by rw [hz,TensorProduct.tmul_zero])⟩
  rw [he]
  constructor
  · intro hx
    apply GaloisProjection.one_injective E (K := K)
    change (1:E) ⊗ₜ[K] s.select (active s P) x = (1:E) ⊗ₜ[K] (0:R)
    apply s.separate
    intro i
    rw [h.read_select,TensorProduct.tmul_zero,map_zero]
    split
    · next hi => exact hx i hi
    · rfl
  intro hx i hi
  have e := h.read_select i x
  rw [hx,TensorProduct.tmul_zero,map_zero,ite_eq_left hi] at e
  exact e.symm

theorem equal (x y : R) : f x = f y ↔ s.select (active s P) x = s.select (active s P) y := by
  simpa only [map_sub,sub_eq_zero] using h.zero_iff (x-y)

theorem fix (x : R) : f (s.select (active s P) x) = f x :=
  (h.equal (s.select (active s P) x) x).mpr (LinearMap.congr_fun (s.select_idem (active s P)) x)

theorem inactive {a : s.Index} (hn : a ∉ active s P) (x : R) : f (s.projection a x) = 0 := by
  rw [h.zero_iff]
  have he := LinearMap.congr_fun (s.select_projection (active s P) a) x
  rw [ite_eq_right hn] at he
  exact he

end Cut

end
end PhaseTwo.OrbitGroundFace
