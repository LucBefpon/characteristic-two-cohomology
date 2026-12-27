import PhaseTwo.EtaleNeighborhoodComparison
import PhaseTwo.EtaleNeighborhoodComponent

/-! # A principal open and closed diagonal on the relative product -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open Algebra.TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]


abbrev diagonalIdeal (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  RingHom.ker (lmul' R (S := S))

theorem diagonal_sq (h : SquareZero R S) :
    diagonalIdeal R S ≤ (diagonalIdeal R S)^2 := by
  let D := S ⊗[R] S
  let I := diagonalIdeal R S
  let z := Ideal.Quotient.mkₐ R (I^2)
  let J := I.map z
  have hj : J^2 = ⊥ := by
    unfold J
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  let i : S →ₐ[R] D := includeLeft
  let j : S →ₐ[R] D := includeRight
  have he : z.comp i = z.comp j := by
    apply (h J hj).injective
    apply AlgHom.ext
    intro a
    apply Ideal.Quotient.eq.mpr
    change z (i a) - z (j a) ∈ J
    rw [← map_sub]
    have hu : i a - j a ∈ I := by
      change lmul' R (a ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] a) = 0
      rw [map_sub,lmul'_apply_tmul,lmul'_apply_tmul,mul_one,one_mul,sub_self]
    exact Ideal.mem_map_of_mem z hu
  have he' : z = (z.comp i).comp (lmul' R) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    have hm : a ⊗ₜ[R] b = i a * j b := by
      change a ⊗ₜ[R] b = a ⊗ₜ[R] (1 : S) * (1 : S) ⊗ₜ[R] b
      rw [tmul_mul_tmul,mul_one,one_mul]
    have hb : z (j b) = z (i b) := DFunLike.congr_fun he.symm b
    rw [AlgHom.comp_apply,lmul'_apply_tmul,hm,map_mul,hb,AlgHom.comp_apply,map_mul,map_mul]
  intro a ha
  have hzero : z a = 0 := by
    rw [he',AlgHom.comp_apply,show lmul' R a = 0 from ha,map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzero

theorem diagonal_cut [IsNoetherianRing S] [Algebra.FiniteType R S] (h : SquareZero R S) :
    ∃ t : S ⊗[R] S, lmul' R t = 1 ∧ (∀ a, lmul' R a = 0 → t * a = 0) ∧
      IsIdempotentElem t ∧ Nonempty (Localization.Away t ≃ₐ[R] S) := by
  let := Algebra.FiniteType.isNoetherianRing S (S ⊗[R] S)
  let I := diagonalIdeal R S
  have hi : I ≤ I • I := by
    have hh := diagonal_sq h
    rw [pow_two] at hh
    exact hh
  obtain ⟨e,he,he'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I I
    (Ideal.fg_of_isNoetherianRing I) hi
  let t := 1 - e
  have ht : lmul' R t = 1 := by
    rw [show t = _ from rfl,map_sub,map_one,show lmul' R e = 0 from he,sub_zero]
  have hz (a : S ⊗[R] S) (ha : lmul' R a = 0) : t * a = 0 := by
    rw [show t = _ from rfl,sub_mul,one_mul,show e * a = a from he' a ha,sub_self]
  have hs : Function.Surjective (lmul' R (S := S)) :=
    fun x => ⟨x ⊗ₜ[R] (1 : S),by rw [lmul'_apply_tmul,mul_one]⟩
  exact ⟨t,ht,hz,iso_component (lmul' R) hs t ht hz⟩


end
end PhaseTwo.EtaleNeighborhood
