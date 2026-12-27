import PhaseTwo.ManuscriptSubgroupsTangentProduct

/-! # Corollary 10.3, correcting a lift by a derivation -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol.Jets PhaseTwo.ManuscriptBound
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  [CommRing T] [Algebra K T] {n : ℕ}

namespace Jet

def deform (hn : 0 < n) (d : R →ₐ[K] Trunc K (n+1)) (L : R →ₗ[K] K)
    (h : LeibnizAt ((origin K K (Nat.succ_pos n)).comp d) L) : R →ₐ[K] Trunc K (n+1) := by
  have h₁ : L 1 = 0 := by
    have he := h 1 1
    rw [one_mul,map_one ((origin K K (Nat.succ_pos n)).comp d),one_mul] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  exact {
    toFun := fun x => d x + bump K n (L x)
    map_zero' := by rw [map_zero,map_zero,map_zero,zero_add]
    map_one' := by rw [map_one,h₁,map_zero,add_zero]
    map_mul' := fun x y => by rw [map_mul,h x y,bumped_mul hn];rfl
    map_add' := fun x y => by rw [map_add,map_add,map_add,add_add_add_comm]
    commutes' := fun c => by
      have hc : L (algebraMap K R c) = 0 := by
        rw [Algebra.algebraMap_eq_smul_one,map_smul,h₁,smul_zero]
      rw [hc,map_zero,add_zero,d.commutes]
  }

theorem deform_apply (hn : 0 < n) (d : R →ₐ[K] Trunc K (n+1)) (L : R →ₗ[K] K)
    (h : LeibnizAt ((origin K K (Nat.succ_pos n)).comp d) L) (r : R) :
    deform hn d L h r = d r + bump K n (L r) := rfl

theorem trunc_deform (hn : 0 < n) (d : R →ₐ[K] Trunc K (n+1)) (L : R →ₗ[K] K)
    (h : LeibnizAt ((origin K K (Nat.succ_pos n)).comp d) L) :
    (truncate K n).comp (deform hn d L h) = (truncate K n).comp d := by
  apply AlgHom.ext
  intro r
  rw [AlgHom.comp_apply,deform_apply,map_add,truncate_bump,add_zero,AlgHom.comp_apply]

theorem dual {a : R →ₐ[K] K} {L : R →ₗ[K] K} (h : LeibnizAt a L) :
    ∃ d : R →ₐ[K] Trunc K 2, (DualTest.origin K K).comp d = a ∧
      ∀ x, DualTest.slope K K (d x) = L x := by
  let c := (DualTest.constant K K).comp a
  have he : (origin K K (by decide : 0 < 2)).comp c = a :=
    AlgHom.ext fun _ => DualTest.origin_constant _
  have hL : LeibnizAt ((origin K K (by decide : 0 < 2)).comp c) L := he.symm ▸ h
  refine ⟨deform (by decide : 0 < 1) c L hL,AlgHom.ext fun x => ?_,fun x => ?_⟩
  · rw [AlgHom.comp_apply,deform_apply,map_add,
      show DualTest.origin K K (bump K 1 (L x)) = 0 from origin_bump (by decide : 0 < 1) _,add_zero]
    exact DFunLike.congr_fun he x
  rw [deform_apply,map_add,show DualTest.slope K K (c x) = 0 from DualTest.slope_constant _,
    zero_add,bump,LinearMap.comp_apply,AlgHom.toLinearMap_apply,DualTest.slope_cut,
    Polynomial.coeff_monomial,Finsupp.single_eq_same]

end Jet

end
end PhaseTwo.ManuscriptSubgroups
