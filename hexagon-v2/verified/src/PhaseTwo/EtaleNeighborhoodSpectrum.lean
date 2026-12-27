import PhaseTwo.EtaleNeighborhoodCover
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # The prime spectrum of a pure affine extension maps onto the base -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PrimeSpectrum
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]


theorem pure_contract (h : Pure R S) (I : Ideal R) {x : R}
    (hx : algebraMap R S x ∈ I.map (algebraMap R S)) : x ∈ I := by
  let q := Ideal.Quotient.mk I
  have hz (s : S) (hs : s ∈ I.map (algebraMap R S)) :
      s ⊗ₜ[R] q 1 = 0 := by
    rw [← Ideal.span_eq I,Ideal.map_span] at hs
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,ha,rfl⟩ := hy
      rw [Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul,Algebra.smul_def,
        map_one,mul_one,show algebraMap R (R ⧸ I) a = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr ha,TensorProduct.tmul_zero]
    | zero => rw [TensorProduct.zero_tmul]
    | add _ _ _ _ hu hv => rw [TensorProduct.add_tmul,hu,hv,zero_add]
    | smul b _ _ hu => rw [← TensorProduct.smul_tmul',hu,smul_zero]
  have he := hz _ hx
  rw [Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul,Algebra.smul_def,map_one,
    mul_one] at he
  have hq : q x = 0 := h (R ⧸ I) (he.trans (TensorProduct.tmul_zero _ _).symm)
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq

theorem pure_spectrum (h : Pure R S) :
    Function.Surjective (comap (algebraMap R S)) := by
  intro p
  let I := p.asIdeal
  let M := I.primeCompl.map (algebraMap R S)
  let J := I.map (algebraMap R S)
  have hd : Disjoint (J : Set S) (M : Set S) := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨x,hx,rfl⟩
    exact hx (pure_contract h I hy)
  obtain ⟨Q,hQ,hJQ,hQM⟩ := Ideal.exists_le_prime_disjoint J M hd
  refine ⟨⟨Q,hQ⟩,PrimeSpectrum.ext ?_⟩
  apply le_antisymm
  · intro a ha
    by_contra hn
    exact Set.disjoint_left.mp hQM ha ⟨a,hn,rfl⟩
  exact Ideal.map_le_iff_le_comap.mp hJQ

omit [Algebra R S] in
theorem fppf_spectrum {f : R →+* S} (h : Fppf f) : Function.Surjective (comap f) := by
  let := f.toAlgebra
  have hh : Faithful R S := h.ff
  exact pure_spectrum hh.pure


end
end PhaseTwo.EtaleNeighborhood
