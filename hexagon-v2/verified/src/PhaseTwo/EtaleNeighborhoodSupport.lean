import CharTwo.Intersection
import CharTwo.VertexCharacters
import CharTwo.VertexOrbitOpenFlat

/-! # Detection by rational jets for finite type algebras with nilpotents -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

theorem map_power {I : Ideal R} {J : Ideal S} (g : R →+* S)
    (h : ∀ r ∈ I, g r ∈ J) {n : ℕ} {r : R} (hr : r ∈ I^n) :
    g r ∈ J^n := by
  have hg : Ideal.map g I ≤ J := Ideal.map_le_iff_le_comap.mpr (fun {x} => h x)
  have hm := Ideal.mem_map_of_mem g hr
  rw [Ideal.map_pow] at hm
  exact (pow_le_pow_left' hg n) hm

theorem zero_of_jets [IsAlgClosed K] [Algebra K R] [Algebra.FiniteType K R]
    {x : R} (h : ∀ (v : R →ₐ[K] K) (n : ℕ), x ∈ (RingHom.ker v)^n) : x = 0 := by
  let := Algebra.FiniteType.isNoetherianRing K R
  let I : Ideal R := LinearMap.ker (LinearMap.mulRight R x)
  by_contra hn
  have hi : I ≠ ⊤ := by
    intro ht
    have he : 1 * x = 0 := I.eq_top_iff_one.mp ht
    exact hn ((one_mul x).symm.trans he)
  obtain ⟨Q,hQ,hIQ⟩ := Ideal.exists_le_maximal I hi
  obtain ⟨w,hw⟩ := Vertex.maximal_character K Q
  obtain ⟨e,he,hfix⟩ := krull_intersection_factor (RingHom.ker w)
  have hn' : (1-e) ∈ I := by
    change (1-e) * x = 0
    rw [sub_mul,one_mul,hfix x (h w),sub_self]
  have hq : (1-e) ∈ RingHom.ker w := hw.symm ▸ hIQ hn'
  rw [RingHom.mem_ker,map_sub,map_one,(RingHom.mem_ker.mp he),sub_zero] at hq
  exact one_ne_zero hq


end
end PhaseTwo.EtaleNeighborhood
