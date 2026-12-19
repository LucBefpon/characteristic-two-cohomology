import CharTwo.CartanAlgebra
import CharTwo.IndexedLift
import CharTwo.ActionSubquotient

/-!
# The rational action on an increasing associated graded

The original coaction followed by the map to a successive quotient
defines the coaction on terms. Extensions of the linear quotient maps
off the filtered subspaces are auxiliary. The resulting coaction on
the graded algebra is characterized by all its coefficient operators.
-/
namespace CharTwo.Increasing
open AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} (J : Increasing K B) (X : G.AlgebraAction B)

def Induced (Y : G.AlgebraAction J.Gr) : Prop :=
  ∀ (m : ℤ) (x : J.space m) (u : G.Dual), ∃ h : X.rep.action u x.val ∈ J.space m,
    Y.rep.action u (J.term m x) = J.term m ⟨_,h⟩

theorem induced_unique {Y Z : G.AlgebraAction J.Gr} (h : J.Induced X Y) (k : J.Induced X Z) :
    Y.ρ = Z.ρ := by
  apply AlgHom.ext
  intro z
  apply Bar.FiniteGroup.slice_ext_right
  intro v
  let u := Dual.ofLin G v
  change Y.rep.action u z = Z.rep.action u z
  induction z using J.induction with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | hom m x =>
    obtain ⟨_,he⟩ := h m x u
    obtain ⟨_,ke⟩ := k m x u
    exact he.trans ke.symm

set_option maxHeartbeats 600000 in
theorem induced_equiv {C : Type} [CommRing C] [Algebra K C] (e : J.Gr ≃ₐ[K] C)
    (hd : G.separating)
    (stable : ∀ (m : ℤ) (b : B), b ∈ J.space m → ∀ u : G.Dual, X.rep.action u b ∈ J.space m) :
    ∃ Y : G.AlgebraAction C, ∀ (m : ℤ) (x : J.space m) (u : G.Dual),
      Y.rep.action u (e (J.term m x)) =
        e (J.term m ⟨_,stable m x.val x.property u⟩) := by
  choose p hp using fun m => (e.toLinearMap.comp (J.term m)).exists_extend
  let q (m : ℤ) (x : J.space m) (u : G.Dual) : J.space m :=
    ⟨_, stable m x.val x.property u⟩
  let t (m : ℤ) : J.space m →ₗ[K] C ⊗[K] A :=
    (TensorProduct.map (p m) LinearMap.id).comp (X.ρ.toLinearMap.comp (J.space m).subtype)
  have ht (m : ℤ) (x : J.space m) (u : G.Dual) :
      Bar.FiniteGroup.slice u.lin (t m x) = e (J.term m (q m x u)) := by
    change Bar.FiniteGroup.slice _ (TensorProduct.map (p m) LinearMap.id (X.ρ x.val)) = _
    rw [Bar.FiniteGroup.slice_map]
    exact LinearMap.congr_fun (hp m) (q m x u)
  have he (m : ℤ) (x : J.space m) (g : G.Point K) :
      specialize C g (t m x) = e (J.term m (q m x (G.pointDual g))) := by
    rw [specialize_apply]
    exact ht m x (G.pointDual g)
  have hv (m : ℤ) (x : J.space m) (g : G.Point K) :
      (q m x (G.pointDual g)).val = X.act g x.val := (X.act_apply _ _).symm
  have h₁ : t 0 ⟨1,J.one⟩ = 1 := by
    apply hd.specialize_ext (B := C)
    intro g
    rw [map_one,he]
    rw [← map_one e]
    apply congrArg e
    exact (congrArg (J.term 0) (Subtype.ext ((hv _ _ _).trans (map_one _)))).trans J.term_one
  have hm (i j : ℤ) (x : J.space i) (y : J.space j) :
      t (i+j) ⟨x.val*y.val,J.mul x.property y.property⟩ = t i x * t j y := by
    apply hd.specialize_ext (B := C)
    intro g
    rw [map_mul,he,he,he,← map_mul,J.term_mul]
    apply congrArg e
    apply congrArg (J.term _)
    apply Subtype.ext
    rw [hv]
    exact (map_mul (X.act g) x.val y.val).trans (congrArg₂ (·*·) (hv i x g) (hv j y g)).symm
  have hz (i : ℤ) (x : J.space i) (hx : x.val ∈ J.space (i-1)) : t i x = 0 := by
    apply Bar.FiniteGroup.slice_ext_right (M := C)
    intro u
    rw [map_zero]
    exact (ht i x (Dual.ofLin G u)).trans
      ((congrArg e ((J.term_zero_iff _).mpr (stable _ _ hx _))).trans (map_zero e))
  let ρ := (J.descend t h₁ hm hz).comp e.symm.toAlgHom
  have ho (m : ℤ) (x : J.space m) (u : G.Dual) :
      AlgebraAction.operator G ρ u (e (J.term m x)) = e (J.term m (q m x u)) := by
    change Bar.FiniteGroup.slice _ (J.descend t h₁ hm hz (e.symm (e (J.term m x)))) = _
    rw [e.symm_apply_apply,J.descend_term,ht]
  have hone (z : C) : AlgebraAction.operator G ρ 1 z = z := by
    obtain ⟨z,rfl⟩ := e.surjective z
    induction z using J.induction with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | hom m x =>
      rw [ho]
      apply congrArg e
      apply congrArg (J.term m)
      exact Subtype.ext (by change X.rep.action 1 x.val = _; rw [map_one,one_apply_eq_self])
  have hmul (u v : G.Dual) (z : C) :
      AlgebraAction.operator G ρ (u*v) z =
        AlgebraAction.operator G ρ u (AlgebraAction.operator G ρ v z) := by
    obtain ⟨z,rfl⟩ := e.surjective z
    induction z using J.induction with
    | zero => rw [map_zero,map_zero,map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | hom m x =>
      rw [ho,ho,ho]
      apply congrArg e
      apply congrArg (J.term m)
      exact Subtype.ext (by change X.rep.action (u*v) x.val = _; rw [map_mul]; rfl)
  exact ⟨AlgebraAction.ofOperator G ρ hone hmul,ho⟩


theorem induced_exists (hd : G.separating)
    (stable : ∀ (m : ℤ) (b : B), b ∈ J.space m → ∀ u : G.Dual, X.rep.action u b ∈ J.space m) :
    ∃ Y : G.AlgebraAction J.Gr, J.Induced X Y := by
  obtain ⟨Y,hY⟩ := J.induced_equiv (C := J.Gr) X (AlgEquiv.refl (R := K) (A₁ := J.Gr)) hd stable
  exact ⟨Y,fun m x u => ⟨_,hY m x u⟩⟩

end
end CharTwo.Increasing
