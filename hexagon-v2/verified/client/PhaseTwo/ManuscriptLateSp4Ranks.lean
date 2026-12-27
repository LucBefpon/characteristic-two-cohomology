import PhaseTwo.ManuscriptLateSp4
import ExtensionA204.FaceAndDoubleRees

/-! # Example 12.3, the two coordinate axes on geometric points -/

namespace PhaseTwo.ManuscriptLate.SpFour
noncomputable section
open CharTwo CharTwo.Sp4 CharTwo.AffineGroup
open CharTwo.ExtensionA204.FaceAndDoubleRees
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharP K 2]

private theorem rank_test (M : Matrix (Fin 4) (Fin 4) K) (hs : M.transpose = M) :
    M.rank ≤ 1 ↔ ∀ i j, M i i * M j j + M i j ^ 2 = 0 := by
  by_cases hz : M = 0
  · subst M
    simp
  obtain ⟨r,c,hne⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! h
    exact hz (Matrix.ext h)
  have hc : M.col c ≠ 0 := fun h => hne (congrFun h r)
  let U := Submodule.span K (Set.range M.col)
  let W := Submodule.span K {M.col c}
  have hsub : W ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (Submodule.subset_span (Set.mem_range_self c)))
  have hW : Module.finrank K W = 1 := finrank_span_singleton hc
  rw [Matrix.rank_eq_finrank_span_cols]
  constructor
  · intro h
    have hu : W = U := Submodule.eq_of_le_of_finrank_le hsub (h.trans hW.ge)
    have col (j : Fin 4) : ∃ t : K, t • M.col c = M.col j := by
      apply Submodule.mem_span_singleton.mp
      rw [show Submodule.span K {M.col c} = U from hu]
      exact Submodule.subset_span (Set.mem_range_self j)
    intro i j
    obtain ⟨a,ha⟩ := col i
    obtain ⟨b,hb⟩ := col j
    have he : M i i * M j j = M i j * M j i := by
      change M.col i i * M.col j j = M.col j i * M.col i j
      rw [← ha,← hb]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    have hij : M j i = M i j := congrFun (congrFun hs i) j
    rw [he,hij,pow_two,CharTwo.twice K]
  intro h
  have sq (i j : Fin 4) : M i j ^ 2 = M i i * M j j := by
    have ht := h i j
    exact add_left_cancel (ht.trans (CharTwo.twice K _).symm)
  have minor (i j : Fin 4) : M i j * M r c = M r j * M i c := by
    apply frobenius_inj K 2
    change (M i j * M r c)^2 = (M r j * M i c)^2
    rw [mul_pow,mul_pow,sq,sq,sq,sq]
    ring
  suffices U ≤ W from (Submodule.finrank_mono this).trans hW.le
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply Submodule.mem_span_singleton.mpr
  refine ⟨M r j / M r c,funext fun i => ?_⟩
  change M r j / M r c * M i c = M i j
  rw [div_mul_eq_mul_div,div_eq_iff hne,minor]

/-- A point of the reduced restricted nullcone, in Lie coordinates. -/
abbrev Point (K : Type) [Field K] [CharP K 2] :=
  {x : (group K).lie // (group K).rsq x = 0}

def matrix (x : Point K) : Matrix (Fin 4) (Fin 4) K := (lieSymEquiv K x.val).val

/-- Values of the actual cohomology classes on the reduced cone. -/
def value (x : Point K) : B' K →ₐ[K] K :=
  (coneEval x.val x.property).comp ((group K).polyD.eval.comp (presentationPolyH K).toAlgHom)

theorem value_v (x : Point K) (i : Fin 4) : value x (vB K i) = matrix x i i := by
  rw [value,AlgHom.comp_apply,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,presentationPolyH_vB,
    vCls,Differential.eval_cls,coneEval_poly,matrix,lieSymEquiv_apply]
  rfl

theorem value_p (x : Point K) (i j : Fin 4) :
    value x (pB K i j) = matrix x i i * matrix x j j + matrix x i j ^ 2 := by
  rw [value,AlgHom.comp_apply,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,presentationPolyH_pB,
    pCls,Differential.eval_cls,coneEval_poly,matrix,lieSymEquiv_apply,lieSymEquiv_apply,
    lieSymEquiv_apply]
  change (group K).model.atVector x.val (pPoly K i j) = _
  rw [pPoly,map_add,map_mul,map_pow]

theorem rank_axis (x : Point K) :
    (matrix x).rank ≤ 1 ↔ ∀ i j, value x (pB K i j) = 0 := by
  simp_rw [value_p]
  exact rank_test _ (lieSymEquiv K x.val).property

/-- A symmetric matrix in characteristic two is alternating precisely
when its diagonal vanishes. -/
def Alternating (x : Point K) : Prop := ∀ i, matrix x i i = 0

theorem alternating_axis (x : Point K) :
    Alternating x ↔ ∀ i, value x (vB K i) = 0 := by
  simp only [Alternating,value_v]

theorem axes_meet (x : Point K) :
    (matrix x).rank ≤ 1 ∧ Alternating x ↔ x.val = 0 := by
  constructor
  · rintro ⟨hr,ha⟩
    apply (lieSymEquiv K).injective
    rw [map_zero]
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    have hp := (rank_axis x).mp hr i j
    rw [value_p,ha i,zero_mul,zero_add] at hp
    exact IsNilpotent.eq_zero ⟨2,hp⟩
  intro hz
  have hm : matrix x = 0 := by rw [matrix,hz,map_zero]; rfl
  simp [Alternating,hm]

theorem value_surjective [IsAlgClosed K] : Function.Surjective (value (K := K)) := by
  intro f
  obtain ⟨v,hv,he⟩ := Vertex.character_point
    (f.comp (presentationPolyH K).symm.toAlgHom)
  obtain ⟨x,hx,h⟩ := exists_coneEval_of_algHom (group K) (Vertex.coneEval hv)
  refine ⟨⟨x,hx⟩,AlgHom.ext fun a => ?_⟩
  have e := DFunLike.congr_fun he (presentationPolyH K a)
  rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] at e
  change coneEval x hx ((group K).polyD.eval (presentationPolyH K a)) = f a
  rw [← h,e]
  obtain ⟨z,hz⟩ := (group K).polyD.cls_surjective (presentationPolyH K a)
  rw [← hz,Differential.eval_cls,Vertex.coneEval_restrict,Vertex.pointEval_cls]

end
end PhaseTwo.ManuscriptLate.SpFour
