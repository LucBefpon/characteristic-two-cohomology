import PhaseTwo.GaloisBlockSums
import PhaseTwo.GaloisCommutantProjection

/-! # The kernel criterion forces the surviving labels to be a union of Galois orbits -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}


def extendMap (E : Type) [Field E] [Algebra K E] (f : R →ₐ[K] S) :
    E ⊗[K] R →ₐ[E] E ⊗[K] S := Algebra.TensorProduct.map (AlgHom.id E E) f

theorem extendMap_tmul (c : E) (x : R) :
    extendMap E f (c ⊗ₜ[K] x) = c ⊗ₜ[K] f x := rfl

theorem extendMap_permute (σ : E ≃ₐ[K] E) (x : E ⊗[K] R) :
    extendMap E f (permute σ x) = permute σ (extendMap E f x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul c x => rw [permute_tmul,extendMap_tmul,extendMap_tmul,permute_tmul]

def Cut (s : System K E R I) (f : R →ₐ[K] S) (P : Set I) : Prop :=
  ∀ z, extendMap E f z = 0 ↔ ∀ i ∈ P, s.pr i z = 0

namespace Cut
variable (h : Cut s f P)
include h

theorem visible (i : I) : i ∈ P ↔ ∃ z, extendMap E f (s.pr i z) ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨z,hz⟩ := s.label_exists i
    exact ⟨z,fun k => hz ((LinearMap.congr_fun (s.idem i) z).symm.trans ((h _).mp k i hi))⟩
  rintro ⟨z,hz⟩
  by_contra hi
  apply hz
  exact (h _).mpr fun j hj => LinearMap.congr_fun (s.disjoint (show j ≠ i from
    fun e => hi (e ▸ hj))) z

theorem move (σ : E ≃ₐ[K] E) {i : I} (hi : i ∈ P) : s.move σ i ∈ P := by
  obtain ⟨z,hz⟩ := (h.visible i).mp hi
  refine (h.visible _).mpr ⟨permute σ z,?_⟩
  rw [s.move_pr,extendMap_permute]
  exact GaloisBlock.System.permute_ne_zero σ hz

theorem move_iff (σ : E ≃ₐ[K] E) (i : I) : s.move σ i ∈ P ↔ i ∈ P := by
  refine ⟨fun he => ?_,h.move σ⟩
  have hm := h.move σ⁻¹ he
  rwa [← s.move_mul,inv_mul_cancel,s.move_one] at hm

variable [FiniteDimensional K E]

theorem orbit_iff {i j : I} (hj : j ∈ s.orbit i) : j ∈ P ↔ i ∈ P := by
  obtain ⟨σ,rfl⟩ := s.mem_orbit.mp hj
  exact h.move_iff σ i

end Cut

def active (s : System K E R I) [FiniteDimensional K E] (P : Set I) : Set s.Index :=
  {a | s.choose a ∈ P}

variable [FiniteDimensional K E] (h : Cut s f P)
include h

theorem Cut.active_index (i : I) : s.index i ∈ active s P ↔ i ∈ P :=
  h.orbit_iff (s.index_iff.mp (s.index_choose (s.index i)))

theorem Cut.active_iff {a : s.Index} {i : I} (hi : i ∈ a.val) : a ∈ active s P ↔ i ∈ P := by
  obtain ⟨j,rfl⟩ := s.index_onto a
  exact (h.active_index j).trans (h.orbit_iff hi).symm

end
end PhaseTwo.OrbitGroundFace
