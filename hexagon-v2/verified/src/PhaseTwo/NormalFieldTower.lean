import PhaseTwo.NormalFieldSquare

/-! # Comparing the canonical normalization maps in a tower -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B]
    [CommRing U] [Algebra L U]
    {M V : Type} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [CommRing V] [Algebra M V] {f : B →+* U} {q : U →+* V} {r : B →+* V}
    (hb : Scalar.Extends K L f) (hu : Scalar.Extends L M q) (hv : Scalar.Extends K M r)
open Algebra.TensorProduct

include hb hv in
theorem above :
    ∃ q : U →+* V, Scalar.Extends L M q ∧ ∀ b, q (f b) = r b := by
  let e : M ⊗[L] U ≃ₐ[M] V :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : M ≃ₐ[M] M) hb.equiv.symm).trans
      ((cancelBaseChange K L M M B).trans hv.equiv)
  let t := includeRight (R := L) (A := M) (B := U)
  refine ⟨e.toAlgHom.toRingHom.comp t.toRingHom,⟨e,fun _ => rfl⟩,fun b => ?_⟩
  change hv.equiv (cancelBaseChange K L M M B
    (Algebra.TensorProduct.map (AlgHom.id M M) hb.equiv.symm.toAlgHom (1 ⊗ₜ[L] f b))) = _
  rw [map_tmul,AlgHom.id_apply,AlgEquiv.coe_toAlgHom,← hb.equiv_one,
    hb.equiv.symm_apply_apply,cancelBaseChange_tmul,one_smul,hv.equiv_one]

include hb hu in
theorem composed (he : ∀ b, q (f b) = r b) : Scalar.Extends K M r := by
  let e : M ⊗[K] B ≃ₐ[M] V :=
    (cancelBaseChange K L M M B).symm.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : M ≃ₐ[M] M) hb.equiv).trans hu.equiv)
  refine ⟨e,fun b => ?_⟩
  change hu.equiv (Algebra.TensorProduct.map (AlgHom.id M M) hb.equiv.toAlgHom
    ((cancelBaseChange K L M M B).symm (1 ⊗ₜ[K] b))) = _
  have h : (cancelBaseChange K L M M B).symm (1 ⊗ₜ[K] b) = 1 ⊗ₜ[L] (1 ⊗ₜ[K] b) := by
    apply (cancelBaseChange K L M M B).injective
    rw [AlgEquiv.apply_symm_apply,cancelBaseChange_tmul,one_smul]
  rw [h,map_tmul,AlgHom.id_apply,AlgEquiv.coe_toAlgHom,hb.equiv_one,hu.equiv_one,he]

omit [IsScalarTower K L M]
variable [IsDomain B] [IsDomain U] [IsDomain V]

theorem normMap_tower (he : ∀ b, q (f b) = r b) (z : Norm B) :
    normMap hu (normMap hb z) = normMap hv z := by
  obtain ⟨a,b,hn,hz⟩ := norm_fractions (K := K) z
  have h := congrArg (fun t => normMap hu (normMap hb t)) hz
  simp only [map_mul,normMap_apply,he] at h
  apply mul_right_cancel₀ ((map_ne_zero_iff _ (toNorm_injective (K := M))).mpr
    ((map_ne_zero_iff _ hv.injective).mpr hn))
  rw [h,← normMap_apply hv,← normMap_apply hv b,← map_mul,hz]


include hu in
theorem comparison_below (he : ∀ b, q (f b) = r b)
    (h : Scalar.Extends K M (normMap hv)) : Scalar.Extends K L (normMap hb) := by
  have hmap := normMap_tower hb hu hv he
  have ht : Scalar.Extends L M (normMap hu) := by
    refine Scalar.Extends.recognize (normMap_scalar hu) ?_
      (fun _ _ hz _ hk => norm_independent hu _ _ hz hk)
    intro x
    refine Submodule.span_mono ?_ (h.spans x)
    rintro _ ⟨t,rfl⟩
    exact ⟨_,hmap t⟩
  refine Scalar.Extends.recognize (normMap_scalar hb) ?_
    (fun _ _ hz _ hk => norm_independent hb _ _ hz hk)
  intro x
  obtain ⟨u,hu'⟩ := Module.Projective.exists_dual_eq_one L (one_ne_zero : (1 : M) ≠ 0)
  obtain ⟨s,hs⟩ := h.expand (normMap hu x)
  have ht' := congrArg (ht.part u) hs
  simp only [map_sum,← hmap,ht.part_smul,ht.part_apply,hu',one_smul] at ht'
  rw [← ht']
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

end PhaseTwo.NormalField
