import PhaseTwo.ManuscriptIntervalProduct

/-! # Corollary 9.4. Coefficient restriction on the invariant chart -/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open PhaseTwo.Residual PhaseTwo.Residual.OpenProduct
open PhaseTwo.Chart (poly_ext)
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 85000

variable {K A B C D ι : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {p q : ℕ}

section
variable (ι : Type) (p q : ℕ) (e : A →ₐ[K] B)

def push : OpenProduct ι p q A →ₐ[K] OpenProduct ι p q B :=
  specialize ((base K ι p q B).comp e) (outer K ι p q B) (ta K ι p q B) (tb K ι p q B)

theorem push_base : (push ι p q e).comp (base K ι p q A) = (base K ι p q B).comp e :=
  specialize_base _ _ _ _

theorem push_outer (i : ι) : push ι p q e (outer K ι p q A i) = outer K ι p q B i :=
  specialize_outer _ _ _ _ i

theorem push_ta (i : Fin p) :
    Units.map (push ι p q e).toRingHom.toMonoidHom (ta K ι p q A i) = ta K ι p q B i :=
  congrFun (specialize_ta _ _ _ _) i

theorem push_tb (i : Fin q) :
    Units.map (push ι p q e).toRingHom.toMonoidHom (tb K ι p q A i) = tb K ι p q B i :=
  congrFun (specialize_tb _ _ _ _) i

theorem push_surj (he : Function.Surjective e) : Function.Surjective (push ι p q e) := by
  apply generated (push ι p q e).range
  · intro y
    obtain ⟨a,rfl⟩ := he y
    exact ⟨_,DFunLike.congr_fun (push_base ι p q e) a⟩
  · intro i
    exact ⟨_,push_outer ι p q e i⟩
  · intro i
    refine ⟨⟨(ta K ι p q A i).val,congrArg Units.val (push_ta ι p q e i)⟩,
      ⟨(ta K ι p q A i)⁻¹.val,?_⟩⟩
    exact congrArg Units.val (congrArg Inv.inv (push_ta ι p q e i))
  intro i
  refine ⟨⟨(tb K ι p q A i).val,congrArg Units.val (push_tb ι p q e i)⟩,
    ⟨(tb K ι p q A i)⁻¹.val,?_⟩⟩
  exact congrArg Units.val (congrArg Inv.inv (push_tb ι p q e i))

theorem push_embed : (push ι p q e).comp (embed K ι p q A) =
    (embed K ι p q B).comp (mapAlgHom e) := by
  apply poly_ext
  · intro a
    rw [AlgHom.comp_apply _ (mapAlgHom e),mapAlgHom_apply,map_C]
    exact DFunLike.congr_fun (push_base ι p q e) a
  intro i
  rw [AlgHom.comp_apply _ (mapAlgHom e),mapAlgHom_apply,map_X]
  rcases i with i | (i|i)
  · exact push_outer ι p q e i
  · have h : push ι p q e (ta K ι p q A i).val = (ta K ι p q B i).val :=
      congrArg Units.val (push_ta ι p q e i)
    rw [ta_val,ta_val,map_add,map_add,map_add,map_one,map_one,map_one,add_right_inj] at h
    exact h
  have h : push ι p q e (tb K ι p q A i).val = (tb K ι p q B i).val :=
    congrArg Units.val (push_tb ι p q e i)
  rw [tb_val,tb_val,map_add,map_add,map_add,map_one,map_one,map_one,add_right_inj] at h
  exact h

theorem push_origin (a : B →ₐ[K] K) : (origin a ι p q).comp (push ι p q e) =
    origin (a.comp e) ι p q := by
  apply OpenProduct.ext
  · rw [AlgHom.comp_assoc,push_base,← AlgHom.comp_assoc,origin_base,origin_base]
  · intro i
    rw [AlgHom.comp_apply,push_outer,origin_outer,origin_outer]
  · intro i
    rw [AlgHom.comp_apply,show push ι p q e (ta K ι p q A i).val = (ta K ι p q B i).val
      from congrArg Units.val (push_ta ι p q e i),origin_ta,origin_ta]
  intro i
  rw [AlgHom.comp_apply,show push ι p q e (tb K ι p q A i).val = (tb K ι p q B i).val
    from congrArg Units.val (push_tb ι p q e i),origin_tb,origin_tb]

end
end
end PhaseTwo.ManuscriptInterval
