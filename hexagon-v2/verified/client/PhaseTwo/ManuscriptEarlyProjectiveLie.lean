import PhaseTwo.ManuscriptEarlyProjectiveDual
import PhaseTwo.ManuscriptEarlyProjectiveTangent
import PhaseTwo.ManuscriptLatePGL4

/-! # The Lie algebra of the projective group is the matrix quotient -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

open CharTwo.G2SL4 PhaseTwo.ManuscriptLate.PGLFour
variable (K) [CharP K 2]

def differential : gl K →ₗ[K] (group K).lie where
  toFun x := vector K x.val
  map_add' := by
    intro x y
    apply tangent_injective K
    change tangent K (vector K (x.val+y.val)) = _
    rw [map_add,tangent_vector,tangent_vector,tangent_vector,map_add]
  map_smul' := by
    intro c x
    apply tangent_injective K
    change tangent K (vector K (c • x.val)) = tangent K (c • vector K x.val)
    rw [map_smul,tangent_vector,tangent_vector,map_smul]

theorem differential_tangent (x : gl K) :
    tangent K (differential K x) = derivative K x.val := tangent_vector K _

theorem differential_kernel (x : gl K) : differential K x = 0 ↔ x ∈ line K := by
  rw [← (tangent_injective K).eq_iff,map_zero,differential_tangent,derivative_scalar,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,Subtype.ext hc.symm⟩
  rintro ⟨c,rfl⟩
  exact ⟨c,rfl⟩

def descend : pgl K →ₗ[K] (group K).lie :=
  (line K).liftQ (differential K) (fun x hx =>
    LinearMap.mem_ker.mpr ((differential_kernel K x).mpr hx))

theorem descend_apply (x : gl K) : descend K (proj K x) = differential K x := rfl

theorem represented (z : pgl K) : ∃ x : gl K, proj K x = z :=
  Submodule.Quotient.mk_surjective (line K) z

theorem descend_bijective : Function.Bijective (descend K) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := represented K z
    exact (Submodule.Quotient.mk_eq_zero (line K)).mpr ((differential_kernel K x).mp hz)
  intro x
  refine ⟨proj K ⟨first K x,Submodule.mem_top⟩,tangent_injective K ?_⟩
  rw [descend_apply,differential_tangent]
  exact (tangent_first K x).symm

theorem descend_sq (z : pgl K) : descend K ((lie K).rsq z) =
    (restrictedLieOfGroup (group K)).rsq (descend K z) := by
  obtain ⟨x,rfl⟩ := represented K z
  apply tangent_injective K
  rw [← (proj K).map_rsq,descend_apply,restrictedLieOfGroup_rsq,tangent_square,
    descend_apply,differential_tangent,differential_tangent]
  exact derivative_square K _

def lieIso : RestrictedLie.Equiv (lie K) (restrictedLieOfGroup (group K)) where
  toLinearEquiv := LinearEquiv.ofBijective (descend K) (descend_bijective K)
  map_rsq' := descend_sq K
  map_bracket' x y := by
    have h := descend_sq K (x+y)
    rw [(lie K).rsq_add,map_add,map_add,map_add,descend_sq,descend_sq,
      (restrictedLieOfGroup _).rsq_add] at h
    exact add_left_cancel h

end
end PhaseTwo.Manuscript.Projective
