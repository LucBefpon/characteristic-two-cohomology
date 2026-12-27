import PhaseTwo.OrbitMaps

/-!
# Symbols on the infinitesimal invariant rings themselves

The symbol map is restriction of the reduction of the scheme tangent
ring. It is an isomorphism onto the Lie-side invariants. Its values on
all order terms are obtained by first taking the ambient symbol.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.Symbol
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension.IntrinsicOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem image_eq (red : G.Reductive) (x : Null G) : GroupImage red x = groupRing red x := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact AlgebraAction.Equivariant.on_first (group_model red x).equiv
      (G.evalT_invariant red.smooth t)
  intro hz
  obtain ⟨a,ha⟩ := cupG_surj red x ⟨z,hz⟩
  exact ⟨splitting red (G.barExt a),congrArg Subtype.val ha⟩

theorem onLie_surj (red : G.Reductive) (x : Null G) : Function.Surjective (onLie red x) :=
  AlgHom.rangeRestrict_surjective _

theorem tangent_embed (red : G.Reductive) (x : Null G) (a : G.FirstExt) :
    tangentMap red x (embed red x (onLie red x a)) = quotient x.property (evalExt red a) := by
  rw [← tangent_commutes,tangentMap_quot,ambient_eval]

theorem tangent_embed_inj (red : G.Reductive) (x : Null G) :
    Function.Injective ((tangentMap red x).comp (embed red x)) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨a,rfl⟩ := onLie_surj red x b
  rw [AlgHom.comp_apply,tangent_embed] at hb
  exact (onLie_zero red x a).mpr hb

theorem tangent_embed_range (red : G.Reductive) (x : Null G) :
    ((tangentMap red x).comp (embed red x)).range = lieRing red x := by
  ext z
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := onLie_surj red x b
    rw [AlgHom.comp_apply,tangent_embed]
    exact AlgebraAction.Equivariant.on_first (cone_model red.smooth x.property).equiv
      (red.extEvaluation a).property
  intro hz
  obtain ⟨v,hv⟩ := cupL_surj red x ⟨z,hz⟩
  refine ⟨onLie red x (G.barExt v),?_⟩
  rw [AlgHom.comp_apply,tangent_embed,evalExt_apply,red.extEvaluation_bar]
  exact congrArg Subtype.val hv

def lieEvaluation (red : G.Reductive) (x : Null G) : LieImage red x ≃ₐ[K] lieRing red x :=
  (AlgEquiv.ofInjective _ (tangent_embed_inj red x)).trans
    (Subalgebra.equivOfEq _ _ (tangent_embed_range red x))

theorem lieEvaluation_val (red : G.Reductive) (x : Null G) (a : LieImage red x) :
    (lieEvaluation red x a).val = tangentMap red x (embed red x a) := rfl

abbrev orderAtOne (red : G.Reductive) (x : Null G) :=
  subFilt (nZ (groupIdeal red x)) (groupRing red x)

theorem symbols_exist (red : G.Reductive) (x : Null G) :
    ∃ e : Gr (orderAtOne red x) ≃ₐ[K] lieRing red x,
      ∀ z, (e z).val = tangentMap red x (grIncl (nZ (groupIdeal red x)) (groupRing red x) z) := by
  have h (U : Subalgebra K (GroupCoord red x)) (he : U = GroupImage red x) :
      ∃ e : Gr (subFilt (nZ (groupIdeal red x)) U) ≃ₐ[K] lieRing red x,
        ∀ z, (e z).val = tangentMap red x (grIncl (nZ (groupIdeal red x)) U z) := by
    subst U
    refine ⟨(symbols red x).trans (lieEvaluation red x),fun z => ?_⟩
    rw [AlgEquiv.trans_apply,lieEvaluation_val,embed,AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply]
  exact h _ (image_eq red x).symm

def actualSymbols (red : G.Reductive) (x : Null G) :
    Gr (orderAtOne red x) ≃ₐ[K] lieRing red x := (symbols_exist red x).choose

theorem actualSymbols_val (red : G.Reductive) (x : Null G) (z : Gr (orderAtOne red x)) :
    (actualSymbols red x z).val =
      tangentMap red x (grIncl (nZ (groupIdeal red x)) (groupRing red x) z) :=
  (symbols_exist red x).choose_spec z

omit [IsAlgClosed K] in
theorem ambient_any (red : G.Reductive) (q : ℕ) (t : G.T) (ht : t ∈ G.F q) :
    ambient red (red.extSymbol (term G.F q t ht)) =
      term (adic (Highest.involutionMaximal G)) q (G.evalT t)
        ((mem_F_iff_evalT_mem_involutionMaximal_pow red _ _).mp ht) := by
  have e : (grSubFiltEquivExt red).symm (red.extSymbol (term G.F q t ht)) =
      (grSubFiltEquivGrF red).symm (term G.F q t ht) := by
    apply (grSubFiltEquivExt red).injective
    rw [AlgEquiv.apply_symm_apply,grSubFiltEquivExt,AlgEquiv.trans_apply,
      AlgEquiv.apply_symm_apply]
  rw [ambient,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,e,grSubFiltEquivGrF_symm_term,grIncl_term]
  exact term_congr _ (evalT_eq_tateEvaluation red _).symm

def fromTate (red : G.Reductive) (x : Null G) : G.T →ₐ[K] groupRing red x :=
  ((groupRes red x).comp G.evalT).codRestrict _ (fun t =>
    AlgebraAction.Equivariant.on_first (group_model red x).equiv (G.evalT_invariant red.smooth t))

theorem tate_filtered (red : G.Reductive) (x : Null G) (q : ℕ) (t : G.T) (ht : t ∈ G.F q) :
    fromTate red x t ∈ orderAtOne red x q := by
  have h := (mem_FZ_iff (groupIdeal red x) q t).mpr (Submodule.mem_sup_left ht)
  exact (order_induced red x q _).mp h

theorem order_is_image (red : G.Reductive) (x : Null G) (q : ℕ) (a : groupRing red x) :
    a ∈ orderAtOne red x q ↔ ∃ t ∈ G.F q, fromTate red x t = a := by
  constructor
  · intro h
    let b : GroupImage red x := ⟨a.val,(image_eq red x).symm ▸ a.property⟩
    have hb := (order_induced red x q b).mpr h
    rw [FZ,Ideal.mem_map_iff_of_surjective (toAZ (groupIdeal red x)).toRingHom
      (toAZ_surjective _)] at hb
    obtain ⟨t,ht,he⟩ := hb
    have eq := congrArg (fun y : GroupImage red x => y.val) he
    exact ⟨t,ht,Subtype.ext eq⟩
  rintro ⟨t,ht,rfl⟩
  exact tate_filtered red x q t ht

theorem actualSymbols_term (red : G.Reductive) (x : Null G) (q : ℕ) (t : G.T) (ht : t ∈ G.F q) :
    (actualSymbols red x (term (orderAtOne red x) q (fromTate red x t)
      (tate_filtered red x q t ht))).val =
        quotient x.property (evalExt red (red.extSymbol (term G.F q t ht))) := by
  rw [actualSymbols_val,grIncl_term,← ambient_eval red,← tangentMap_quot,ambient_any,
    tangentQuot_term]
  rfl

theorem actualSymbols_lift (red : G.Reductive) (x : Null G) (q : ℕ)
    (v : G.H) (hv : v ∈ G.Hq q) :
    ∃ h : cupG red x v ∈ orderAtOne red x q,
      actualSymbols red x (term _ q _ h) = cupL red x v := by
  have h := (G.barExt_mem_iff q v).mpr hv
  have ht := (splitting_spec red).mem_F h
  have hs : red.extSymbol (term G.F q (splitting red (G.barExt v)) ht) = G.barExt v := by
    rw [← G.orderSumEquiv_nat]
    exact (splitting_spec red).symbol_apply h
  refine ⟨tate_filtered red x q _ ht,Subtype.ext ?_⟩
  have he := actualSymbols_term red x q _ ht
  rw [hs,evalExt_apply,red.extEvaluation_bar] at he
  exact he

end
end PhaseTwo.Orbit
