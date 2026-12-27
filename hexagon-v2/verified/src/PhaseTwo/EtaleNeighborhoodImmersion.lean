import PhaseTwo.EtaleNeighborhoodDiagonalTest
import PhaseTwo.EtaleNeighborhoodSpectrum

/-! # Open and closed diagonal embeddings of the underlying prime spectra -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PrimeSpectrum Algebra.TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]


theorem diagonal_range {t : S ⊗[R] S} (ht : lmul' R t = 1)
    (hz : ∀ a : S ⊗[R] S, lmul' R a = 0 → t * a = 0) :
    Set.range (comap (lmul' R (S := S)).toRingHom) = ↑(basicOpen t) := by
  let m := (lmul' R (S := S)).toRingHom
  have hs : Function.Surjective m :=
    fun x => ⟨x ⊗ₜ[R] (1 : S),(lmul'_apply_tmul x 1).trans (mul_one x)⟩
  rw [range_comap_of_surjective _ _ hs]
  apply Set.ext
  intro p
  change p ∈ zeroLocus (RingHom.ker m : Set (S ⊗[R] S)) ↔ p ∈ basicOpen t
  rw [mem_zeroLocus,mem_basicOpen]
  constructor
  · intro h hp
    have hh : 1-t ∈ p.asIdeal := h (show 1-t ∈ RingHom.ker m by
      rw [RingHom.mem_ker,map_sub,map_one,show m t = 1 from ht,sub_self])
    have h1 := p.asIdeal.add_mem hh hp
    rw [sub_add_cancel] at h1
    exact p.isPrime.ne_top (p.asIdeal.eq_top_iff_one.mpr h1)
  intro hp x hx
  have hmem : t*x ∈ p.asIdeal := by rw [hz x hx]; exact p.asIdeal.zero_mem
  exact (p.isPrime.mem_or_mem hmem).resolve_left hp

theorem diagonal_embedding [IsNoetherianRing S] [Algebra.FiniteType R S] (h : SquareZero R S) :
    Topology.IsClosedEmbedding (comap (lmul' R (S := S)).toRingHom) ∧
    Topology.IsOpenEmbedding (comap (lmul' R (S := S)).toRingHom) := by
  have hs : Function.Surjective (lmul' R (S := S)).toRingHom :=
    fun x => ⟨x ⊗ₜ[R] (1 : S),(lmul'_apply_tmul x 1).trans (mul_one x)⟩
  have hc := isClosedEmbedding_comap_of_surjective _ _ hs
  obtain ⟨t,ht,hz,_⟩ := diagonal_cut h
  exact ⟨hc,⟨hc.isEmbedding,by rw [diagonal_range ht hz]; exact (basicOpen t).isOpen⟩⟩


end
end PhaseTwo.EtaleNeighborhood
