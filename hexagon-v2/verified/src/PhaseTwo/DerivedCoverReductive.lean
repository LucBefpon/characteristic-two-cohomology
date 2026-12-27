import PhaseTwo.DerivedCoverCentral

/-!
# Reductivity of the new central cover
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.Vertex.Family
variable {X : Type} [Group X]
namespace Realization
variable (D : Realization G I X)

variable [CharP K 2] [Finite I]

theorem no_unipotent_kernel (hn : NoFiniteImage X) {z : D.group.Point K}
    (hz : D.morph.point z = 1) (hu : ∃ k : ℕ, z ^ (2^k : ℕ) = 1) : z = 1 := by
  obtain ⟨k,hk⟩ := hu
  apply D.kernel_ext hn hz (map_one _)
  intro i
  have he (m : ℕ) : (z^m).eval (D.minor i) = (z.eval (D.minor i))^m := by
    induction m with
    | zero => rw [pow_zero,pow_zero,Point.one_eval,D.minor_norm,map_one]
    | succ m h => rw [pow_succ',pow_succ',D.minor_covariant hz,h]
  have hx := he (2^k)
  rw [hk,Point.one_eval,D.minor_norm,map_one] at hx
  rw [Point.one_eval,D.minor_norm,map_one]
  exact (show Function.Injective (frobenius K 2) from frobenius_inj K 2).iterate k
    (by rw [iterate_frobenius,iterate_frobenius,one_pow,hx])

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem reductive (red : G.Reductive) (hn : NoFiniteImage X) (hs : Function.Surjective D.π) :
    D.group.Reductive := by
  let := D.finiteType
  let := D.domain hn
  apply Residual.reductive
  intro S hS hu
  have hp := D.point_surjective hs
  have h : S.map D.morph.point = ⊥ := by
    refine Residual.no_unipotent red _ ?_ ?_
    · constructor
      rintro _ ⟨x,hx,rfl⟩ g
      obtain ⟨y,rfl⟩ := hp g
      exact ⟨_,hS.conj_mem x hx y,by rw [map_mul,map_mul,map_inv]⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨k,hk⟩ := hu x hx
    exact ⟨k,by rw [← map_pow,hk,map_one]⟩
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  exact D.no_unipotent_kernel hn
    ((Subgroup.eq_bot_iff_forall _).mp h _ ⟨x,hx,rfl⟩) (hu x hx)

end Realization
end
end PhaseTwo.DerivedCover

