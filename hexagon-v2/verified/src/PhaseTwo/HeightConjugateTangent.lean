import PhaseTwo.HeightConjugateTorus

/-! # The actual adjoint weights under a semilinear change of coefficients -/

noncomputable section
namespace PhaseTwo.HeightConjugate

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Geometric
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L B A : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra L B] [CommRing A] [Algebra K A]
    {σ : L ≃ₐ[K] L} {G : AffineGroup K A} {Y : AffineGroup L B} {r : ℕ}

namespace Move
variable (u : Move σ Y)

theorem counit (a : B) : Y.ε (u.coeff a) = σ (Y.ε a) := by
  have h := u.eval 1 a
  rw [map_one] at h
  exact h

def covector (v : Y.lie) : B →ₗ[L] L where
  toFun a := σ (v.val.lin (u.coeff.symm a))
  map_add' a b := by rw [map_add,map_add,map_add]
  map_smul' c a := by
    change σ (v.val.lin (u.coeff.symm (c • a))) = c * σ (v.val.lin (u.coeff.symm a))
    have h : u.coeff.symm (c • a) = σ.symm c • u.coeff.symm a := by
      apply u.coeff.injective
      rw [RingEquiv.apply_symm_apply,Algebra.smul_def,Algebra.smul_def,map_mul,u.scalar,
        AlgEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
    rw [h,map_smul,smul_eq_mul,map_mul,AlgEquiv.apply_symm_apply]

theorem covector_eval (v : Y.lie) (a : B) :
    u.covector v (u.coeff a) = σ (v.val.lin a) := by
  change σ (v.val.lin (u.coeff.symm (u.coeff a))) = _
  rw [RingEquiv.symm_apply_apply]

def tangent (v : Y.lie) : Y.lie := by
  refine ⟨Dual.ofLin Y (u.covector v),?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := u.coeff.surjective a
  obtain ⟨b,rfl⟩ := u.coeff.surjective b
  rw [Dual.lin_ofLin,← map_mul,u.covector_eval,u.covector_eval,u.covector_eval,
    u.counit,u.counit,v.property,map_add,map_mul,map_mul]

theorem tangent_eval (v : Y.lie) (a : B) :
    (u.tangent v).val.lin (u.coeff a) = σ (v.val.lin a) := u.covector_eval v a

theorem tangent_inverse (v : Y.lie) : u.symm.tangent (u.tangent v) = v := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  change σ.symm ((u.tangent v).val.lin (u.coeff a)) = v.val.lin a
  rw [u.tangent_eval,AlgEquiv.symm_apply_apply]

theorem bijective : Function.Bijective u.tangent :=
  ⟨Function.LeftInverse.injective u.tangent_inverse,
   fun v => ⟨u.symm.tangent v,u.symm.tangent_inverse v⟩⟩

theorem tangent_zero (v : Y.lie) : u.tangent v = 0 ↔ v = 0 := by
  have h : u.tangent 0 = 0 := by
    apply Subtype.ext
    apply Dual.ext
    intro a
    obtain ⟨a,rfl⟩ := u.coeff.surjective a
    rw [u.tangent_eval]
    exact map_zero σ
  rw [← h,u.bijective.1.eq_iff,h]

theorem tangent_smul (c : L) (v : Y.lie) :
    u.tangent (c • v) = σ c • u.tangent v := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  obtain ⟨a,rfl⟩ := u.coeff.surjective a
  rw [u.tangent_eval]
  change σ (c * v.val.lin a) = σ c * (u.tangent v).val.lin (u.coeff a)
  rw [u.tangent_eval,map_mul]

theorem tangent_sub (M : Subgroup (Y.Point L)) (v : Y.lie) :
    u.tangent v ∈ subgroupLie (u.homeo.sub M) ↔ v ∈ subgroupLie M := by
  constructor
  · intro h a ha
    apply σ.injective
    rw [map_zero,← u.tangent_eval]
    apply h
    intro x hx
    obtain ⟨g,rfl⟩ := u.points.surjective x
    rw [u.eval,ha _ ((u.mem_sub M g).mp hx),map_zero]
  intro h a ha
  obtain ⟨a,rfl⟩ := u.coeff.surjective a
  rw [u.tangent_eval,h,map_zero]
  intro g hg
  apply σ.injective
  rw [map_zero,← u.eval,ha _ ((u.mem_sub M g).mpr hg)]

theorem conjugate_pull (sep : Y.separating) (x : Y.Point L) (a : B) :
    (conjugate (u.points x)).pull (u.coeff a) = u.coeff ((conjugate x).pull a) := by
  apply sep
  intro p
  obtain ⟨g,rfl⟩ := u.points.surjective p
  rw [u.eval,← Hom.point_eval,← Hom.point_eval,conjugate_at,conjugate_at,
    ← map_inv,← map_mul,← map_mul,u.eval]

theorem tangent_ad (sep : Y.separating) (x : Y.Point L) (v : Y.lie) :
    (conjugate (u.points x)⁻¹).tangent (u.tangent v) =
      u.tangent ((conjugate x⁻¹).tangent v) := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  obtain ⟨a,rfl⟩ := u.coeff.surjective a
  rw [← map_inv,Hom.tangent_apply,u.conjugate_pull sep,u.tangent_eval,
    u.tangent_eval,Hom.tangent_apply]

theorem positive (sep : Y.separating) (F : Y.Flag) (a : F.P) :
    (u.flag F).PositiveRoot a ↔ F.PositiveRoot a := by
  constructor
  · rintro ⟨ha,v,hv,hn,hw⟩
    obtain ⟨v,rfl⟩ := u.bijective.2 v
    refine ⟨ha,v,(u.tangent_sub _ _).mp hv,mt (u.tangent_zero v).mpr hn,fun t => ?_⟩
    apply u.bijective.1
    have h := hw (torusMap σ t)
    rw [u.flag_chart,u.tangent_ad sep,character_map] at h
    rw [u.tangent_smul]
    exact h
  rintro ⟨ha,v,hv,hn,hw⟩
  refine ⟨ha,u.tangent v,(u.tangent_sub _ _).mpr hv,mt (u.tangent_zero v).mp hn,fun t => ?_⟩
  obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
  rw [u.flag_chart,u.tangent_ad sep,hw,u.tangent_smul,character_map]
  rfl

end Move
end PhaseTwo.HeightConjugate
end
