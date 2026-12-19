import CharTwo.BarAlternateExt

/-!
# Transport along any pair of comparison maps

Conjugation of representative endomorphisms is multiplicative up to
homotopy. It gives a genuine algebra map on the derived endomorphism
ring, independent of both choices.
-/

namespace CharTwo.Bar.Alternate.Model
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K}
    [CharP K 2] {R S T : Model ε}


namespace Comparison

variable (u : R.Comparison S) (v : S.Comparison R)

def conjugate : R.cycles →ₗ[K] S.cycles where
  toFun F := ⟨u.map.comp (F.val.comp v.map),
    (S.chain_iff S _).mpr (u.chain.comp ((R.closed F).comp v.chain))⟩
  map_add' F G := by
    apply Subtype.ext
    ext x
    exact map_add u.map (F.val (v.map x)) (G.val (v.map x))
  map_smul' c F := by
    apply Subtype.ext
    ext x
    exact u.map.map_smul_of_tower c (F.val (v.map x))

theorem conjugate_val (F : R.cycles) : (u.conjugate v F).val = u.map.comp (F.val.comp v.map) :=
  rfl

theorem conjugate_degree {F : R.cycles} {q : ℕ} (hF : R.Raises R F.val q) :
    S.Raises S (u.conjugate v F).val q := by
  have h := u.degree.comp (hF.comp v.degree)
  rw [zero_add] at h
  exact h

theorem conjugate_one : S.cls (u.conjugate v 1) = 1 := by
  rw [← map_one S.cls]
  exact S.cls_eq_iff.mpr (v.retract u)

theorem conjugate_mul (F G : R.cycles) :
    S.cls (u.conjugate v (F*G)) = S.cls (u.conjugate v F) * S.cls (u.conjugate v G) := by
  rw [← map_mul]
  apply S.cls_eq_iff.mpr
  exact (((u.retract v).pre ((R.closed G).comp v.chain)).post
    (u.chain.comp (R.closed F))).symm

def conjugateClass : R.cycles →ₐ[K] S.Ext :=
  AlgHom.ofLinearMap (S.cls.toLinearMap.comp (u.conjugate v))
    (u.conjugate_one v) (u.conjugate_mul v)

def transport : R.Ext →ₐ[K] S.Ext :=
  Ideal.Quotient.liftₐ R.nullMaps (u.conjugateClass v) (by
    rintro F ⟨t,ht⟩
    have h : R.Homotopic R F.val 0 := ⟨t,by rw [ht,sub_zero]⟩
    have h' := (h.pre v.chain).post u.chain
    rw [LinearMap.zero_comp,LinearMap.comp_zero] at h'
    change S.cls (u.conjugate v F) = 0
    rw [← map_zero S.cls]
    exact S.cls_eq_iff.mpr h')

theorem transport_cls (F : R.cycles) : u.transport v (R.cls F) = S.cls (u.conjugate v F) := rfl

theorem transport_eq (u' : R.Comparison S) (v' : S.Comparison R) :
    u.transport v = u'.transport v' := by
  apply AlgHom.ext
  intro x
  obtain ⟨F,rfl⟩ := R.cls_surjective x
  rw [transport_cls,transport_cls]
  apply S.cls_eq_iff.mpr
  exact ((u.homotopic u').pre ((R.closed F).comp v.chain)).trans
    ((v.homotopic v').post (u'.chain.comp (R.closed F)))

theorem transport_comp (a : S.Comparison T) (b : T.Comparison S) :
    (a.transport b).comp (u.transport v) = (a.comp u).transport (v.comp b) := by
  apply AlgHom.ext
  intro x
  obtain ⟨F,rfl⟩ := R.cls_surjective x
  rfl

theorem transport_id (a b : R.Comparison R) : a.transport b = AlgHom.id K R.Ext := by
  rw [a.transport_eq b (id R) (id R)]
  apply AlgHom.ext
  intro x
  obtain ⟨F,rfl⟩ := R.cls_surjective x
  rfl

theorem transport_cancel :
    (v.transport u).comp (u.transport v) = AlgHom.id K R.Ext :=
  (u.transport_comp v v u).trans (transport_id _ _)

def equivalence : R.Ext ≃ₐ[K] S.Ext :=
  AlgEquiv.ofAlgHom (u.transport v) (v.transport u) (v.transport_cancel u) (u.transport_cancel v)

theorem transport_mem_grade {q : ℕ} {x : R.Ext} (hx : x ∈ R.grade q) :
    u.transport v x ∈ S.grade q := by
  obtain ⟨F,hF,rfl⟩ := hx
  exact ⟨_,u.conjugate_degree v hF,rfl⟩

end Comparison

end
end CharTwo.Bar.Alternate.Model
