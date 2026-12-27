import CharTwo.Increasing

/-! # Functoriality of the integer-graded Rees quotient -/
namespace CharTwo.Increasing
noncomputable section
set_option autoImplicit false
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {U : Increasing K R} {V : Increasing K S}

def Preserves (U : Increasing K R) (V : Increasing K S) (f : R →ₐ[K] S) : Prop :=
  ∀ (m : ℤ) (x : R), x ∈ U.space m → f x ∈ V.space m

namespace Preserves
variable {f : R →ₐ[K] S} (h : U.Preserves V f)

def reesMap : U.rees →ₐ[K] V.rees :=
  ((AddMonoidAlgebra.mapAlgHom ℤ f).comp U.rees.val).codRestrict V.rees
    (fun a m => by
      change ((AddMonoidAlgebra.mapRingHom ℤ f.toRingHom) a.val).coeff m ∈ V.space m
      rw [AddMonoidAlgebra.coeff_mapRingHom]
      exact h m _ (a.property m))

theorem coeff (a : U.rees) (m : ℤ) : (h.reesMap a).val.coeff m = f (a.val.coeff m) :=
  AddMonoidAlgebra.coeff_mapRingHom f.toRingHom a.val m

theorem reesMap_incl (m : ℤ) (x : U.space m) :
    h.reesMap (U.toIndexedAlgebra.incl m x) =
      V.toIndexedAlgebra.incl m ⟨f x.val,h _ _ x.property⟩ :=
  Subtype.ext (AddMonoidAlgebra.mapRingHom_single f.toRingHom m x.val)

def grMap : U.Gr →ₐ[K] V.Gr :=
  Ideal.Quotient.liftₐ U.shift (V.proj.comp h.reesMap) (by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change ∀ m, (h.reesMap a).val.coeff m ∈ V.space (m-1)
    intro m
    rw [h.coeff]
    exact h _ _ (ha m))

theorem grMap_term (m : ℤ) (x : U.space m) :
    h.grMap (U.term m x) = V.term m ⟨f x.val,h _ _ x.property⟩ :=
  congrArg V.proj (h.reesMap_incl m x)

theorem grMap_component (m : ℤ) (z : U.Gr) :
    h.grMap (U.component m z) = V.component m (h.grMap z) := by
  induction z using U.induction with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hom n x =>
    by_cases hn : m = n
    · subst m
      rw [U.component_term,h.grMap_term,V.component_term]
    rw [U.component_other hn,map_zero,h.grMap_term,V.component_other hn]

theorem grMap_grade {m : ℤ} {z : U.Gr} (hz : z ∈ U.grade m) :
    h.grMap z ∈ V.grade m := by
  obtain ⟨x,rfl⟩ := hz
  exact ⟨_,(h.grMap_term m x).symm⟩

end Preserves

theorem grMap_cancel {f : R →ₐ[K] S} {g : S →ₐ[K] R}
    (h : U.Preserves V f) (k : V.Preserves U g) (e : ∀ x, g (f x) = x) :
    k.grMap.comp h.grMap = AlgHom.id K U.Gr := by
  apply AlgHom.ext
  intro z
  rw [AlgHom.comp_apply,AlgHom.id_apply]
  induction z using U.induction with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | hom m x =>
    rw [h.grMap_term,k.grMap_term]
    exact congrArg (U.term m) (Subtype.ext (e x.val))

variable {e : R ≃ₐ[K] S} (h : U.Preserves V e.toAlgHom)
  (k : V.Preserves U e.symm.toAlgHom)

/-- Filtered algebra equivalences act on the actual Rees quotients. -/
def grEquiv : U.Gr ≃ₐ[K] V.Gr :=
  AlgEquiv.ofAlgHom h.grMap k.grMap
    (grMap_cancel k h e.apply_symm_apply) (grMap_cancel h k e.symm_apply_apply)

theorem grEquiv_term (m : ℤ) (x : U.space m) :
    grEquiv h k (U.term m x) = V.term m ⟨e x.val,h _ _ x.property⟩ :=
  h.grMap_term m x

theorem grEquiv_grade (m : ℤ) (z : U.Gr) :
    grEquiv h k z ∈ V.grade m ↔ z ∈ U.grade m := by
  refine ⟨fun hz => ?_,fun hz => h.grMap_grade hz⟩
  have h' : (grEquiv h k).symm (grEquiv h k z) ∈ U.grade m := k.grMap_grade hz
  rwa [AlgEquiv.symm_apply_apply] at h'

end
end CharTwo.Increasing
