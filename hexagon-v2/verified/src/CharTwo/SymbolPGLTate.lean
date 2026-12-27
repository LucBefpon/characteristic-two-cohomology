import CharTwo.SymbolPGLTateProjection

/-!
# Restriction on the actual inversion Tate rings

The filtered homomorphism is already an inclusion before passage to
associated graded. The proof works on fixed representatives and transfers.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup Frontier.Tate Symbol
variable (K : Type) [Field K] [CharP K 2]

abbrev Fixed := fixedRing (group K).σ.toRingHom

def pushFixed (z : Fixed K) : SL2.Fixed K :=
  ⟨incl K z.val,((projection K).inv _).symm.trans (congrArg (incl K) z.prop)⟩

def projectFixed (z : SL2.Fixed K) : Fixed K :=
  ⟨project K z.val,(project_sigma K _).symm.trans (congrArg (project K) z.prop)⟩

theorem pullT_fixed (z : Fixed K) : (projection K).pullT (cls (group K).σ.toRingHom z) =
    cls (S K).σ.toRingHom (pushFixed K z) :=
  mapTate_cls (projection K).pull.toRingHom (projection K).inv z

theorem push_project (z : Fixed K) : projectFixed K (pushFixed K z) = z :=
  Subtype.ext (project_incl K z.val)

theorem project_eq {z w : SL2.Fixed K}
    (he : cls (S K).σ.toRingHom z = cls (S K).σ.toRingHom w) :
    cls (group K).σ.toRingHom (projectFixed K z) = cls (group K).σ.toRingHom (projectFixed K w) := by
  obtain ⟨r,hr⟩ := (cls_eq_iff z w).mp he
  apply (cls_eq_iff _ _).mpr
  refine ⟨project K r,?_⟩
  change project K r + (group K).σ (project K r) = project K z.val - project K w.val
  rw [←project_sigma,←map_add,←map_sub]
  exact congrArg (project K) hr

theorem pullT_injective : Function.Injective (projection K).pullT := by
  intro z w he
  obtain ⟨a,rfl⟩ := cls_surjective _ z
  obtain ⟨b,rfl⟩ := cls_surjective _ w
  rw [pullT_fixed,pullT_fixed] at he
  have h := project_eq K he
  rwa [push_project,push_project] at h

def fixedPoly (p : E K) : Fixed K :=
  ⟨⟨SL2.bc K p.val,bc_even K p.val p.prop⟩,Subtype.ext (SL2.σ_bc K p.val)⟩

theorem pullT_polynomial (p : E K) :
    (projection K).pullT (cls (group K).σ.toRingHom (fixedPoly K p)) = SL2.tate K p.val :=
  pullT_fixed K _

theorem pullT_range (p : P K) :
    SL2.tate K p ∈ (projection K).pullT.range ↔ p ∈ E K := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨a,rfl⟩ := cls_surjective _ z
    change (projection K).pullT (cls (group K).σ.toRingHom a) = SL2.tate K p at hz
    rw [pullT_fixed,SL2.tate_apply] at hz
    have he := project_eq K hz
    rw [push_project] at he
    obtain ⟨q,hq,hf⟩ := bc_project K p
    have he' : projectFixed K (SL2.fixedPoly K p) = fixedPoly K ⟨q,hq⟩ :=
      Subtype.ext (Subtype.ext hf)
    rw [he'] at he
    have e : SL2.tate K p = SL2.tate K q := by
      rw [SL2.tate_apply,←hz,←pullT_fixed,he]
      exact pullT_polynomial K ⟨q,hq⟩
    rwa [(SL2.tate K).injective e]
  intro h
  exact ⟨_,pullT_polynomial K ⟨p,h⟩⟩

def tateRead : (group K).T →ₐ[K] P K := (SL2.tate K).symm.toAlgHom.comp (projection K).pullT

theorem tateRead_mem (z : (group K).T) : tateRead K z ∈ E K := by
  apply (pullT_range K _).mp
  exact ⟨z,((SL2.tate K).apply_symm_apply _).symm⟩

def tate : (group K).T ≃ₐ[K] E K :=
  AlgEquiv.ofBijective ((tateRead K).codRestrict _ (tateRead_mem K)) (by
    constructor
    · exact fun _ _ h => pullT_injective K ((SL2.tate K).symm.injective (congrArg Subtype.val h))
    intro p
    refine ⟨cls (group K).σ.toRingHom (fixedPoly K p),Subtype.ext ?_⟩
    change (SL2.tate K).symm ((projection K).pullT _) = p.val
    rw [pullT_polynomial,AlgEquiv.symm_apply_apply])

theorem pullT (z : (group K).T) :
    (projection K).pullT z = SL2.tate K (tate K z).val :=
  ((SL2.tate K).apply_symm_apply _).symm

theorem tate_polynomial (p : E K) :
    (tate K).symm p = cls (group K).σ.toRingHom (fixedPoly K p) := by
  apply pullT_injective K
  rw [pullT_polynomial,pullT,AlgEquiv.apply_symm_apply]

end
end CharTwo.PGL2
