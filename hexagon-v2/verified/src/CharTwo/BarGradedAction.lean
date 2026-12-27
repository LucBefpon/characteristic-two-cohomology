import CharTwo.BarGradedCore
import CharTwo.VertexRationalMaps
import CharTwo.ActionSubquotient

/-!
# Rational actions on external direct sums

For a quotient family the formula on representatives determines a rational
action on every step and every quotient. Inclusion, quotient and coordinate
maps intertwine the group on all test rings.
-/

noncomputable section

open scoped DirectSum

namespace CharTwo.AffineGroup

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {G : AffineGroup K A}

namespace AlgebraAction

def alongEquiv (Y : G.AlgebraAction C) (e : B ≃ₐ[K] C) : G.AlgebraAction B :=
  (Y.exists_of_injective e.toAlgHom e.injective (fun _ _ => e.surjective _)).choose

theorem alongEquiv_equivariant (Y : G.AlgebraAction C) (e : B ≃ₐ[K] C) :
    (Y.alongEquiv e).Equivariant Y e.toAlgHom :=
  (Y.exists_of_injective e.toAlgHom e.injective (fun _ _ => e.surjective _)).choose_spec

theorem alongEquiv_action (Y : G.AlgebraAction C) (e : B ≃ₐ[K] C) (u : G.Dual) (b : B) :
    e ((Y.alongEquiv e).rep.action u b) = Y.rep.action u (e b) :=
  (Equivariant.on_rep (Y.alongEquiv_equivariant e) u b).symm

theorem alongEquiv_act (Y : G.AlgebraAction C) (e : B ≃ₐ[K] C) (g : G.Point K) (b : B) :
    e ((Y.alongEquiv e).act g b) = Y.act g (e b) :=
  (Equivariant.on_act (Y.alongEquiv_equivariant e) g b).symm

theorem Equivariant.chain {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {Z : G.AlgebraAction D} {e : B ≃ₐ[K] C} {f : C ≃ₐ[K] D}
    (h : X.Equivariant Y e.toAlgHom) (k : Y.Equivariant Z f.toAlgHom) :
    X.Equivariant Z (e.trans f).toAlgHom :=
  equivariant_action.mpr fun u x => (k.on_rep u (e x)).trans (congrArg f (h.on_rep u x))

theorem Equivariant.testBoth {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {e : B ≃ₐ[K] C} (h : X.Equivariant Y e.toAlgHom) :
    Representation.TestMap X.rep Y.rep e.toLinearMap ∧
    Representation.TestMap Y.rep X.rep e.symm.toLinearMap := by
  constructor
  · exact (Representation.intertwines_test _ _ _).mp
      ((Bar.FiniteGroup.intertwines_all _ _ _).mpr (fun u x => h.on_rep u x))
  · apply (Representation.intertwines_test _ _ _).mp
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u x
    apply e.injective
    change e (X.rep.action u (e.symm x)) = e (e.symm (Y.rep.action u x))
    rw [AlgEquiv.apply_symm_apply, ← show Y.rep.action u (e (e.symm x)) =
      e (X.rep.action u (e.symm x)) from h.on_rep _ _, AlgEquiv.apply_symm_apply]

end AlgebraAction

namespace Representation

variable {ι : Type} [DecidableEq ι] (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (Y : G.Representation (⨁ i, V i)) (Z : ∀ i, G.Representation (V i))

theorem insert_injective (i : ι) : Function.Injective (DirectSum.lof K ι V i) := by
  have h (x : V i) : DirectSum.component K ι V i (DirectSum.lof K ι V i x) = x := by
    rw [DirectSum.component.of]
    simp
  exact Function.LeftInverse.injective h

structure DirectAction : Prop where
  insert : ∀ i, TestMap (Z i) Y (DirectSum.lof K ι V i)
  project : ∀ i, TestMap Y (Z i) (DirectSum.component K ι V i)
  lmap : ∀ u : G.Dual, Y.action u = DirectSum.lmap fun i => (Z i).action u

theorem directAction_of_insert (ins : ∀ i, TestMap (Z i) Y (DirectSum.lof K ι V i)) :
    DirectAction V Y Z := by
  have H (u : G.Dual) : Y.action u = DirectSum.lmap fun i => (Z i).action u := by
    apply LinearMap.ext
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | of i x =>
      rw [← DirectSum.lof_eq_of K, DirectSum.lmap_lof]
      exact (Bar.FiniteGroup.intertwines_all _ _ _).mp
        ((intertwines_test _ _ _).mpr (ins i)) u x
  refine ⟨ins,fun i => (intertwines_test _ _ _).mp ?_,H⟩
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  rw [H]
  exact (DirectSum.lmap_apply (R := K) (fun j => (Z j).action u) x i).symm

variable {M : Type} [AddCommGroup M] [Module K M]
    (X : G.Representation M) (F : ι → Submodule K M) (p : ∀ i, F i →ₗ[K] V i)

/-- The ambient action, the actual quotient maps, and the direct sum action. -/
def QuotientAction : Prop :=
  ∃ (W : ∀ i, G.Representation (F i)) (Q : ∀ i, G.Representation (V i)),
    (∀ i, TestMap (W i) X (F i).subtype) ∧
    (∀ i, TestMap (W i) (Q i) (p i)) ∧ DirectAction V Y Q

theorem quotientAction_of_terms (surj : ∀ i, Function.Surjective (p i))
    (ind : ∀ i (x : F i) (u : G.Dual), ∃ h : X.action u x.val ∈ F i,
      Y.action u (DirectSum.lof K ι V i (p i x)) =
        DirectSum.lof K ι V i (p i ⟨_,h⟩)) :
    QuotientAction V Y X F p := by
  have s (i : ι) (u : G.Dual) (x : F i) : X.action u ((F i).subtype x) ∈ (F i).subtype.range :=
    ⟨⟨_,(ind i x u).choose⟩,rfl⟩
  choose W hW using fun i => induce X (F i).subtype (F i).subtype_injective (s i)
  have t (i : ι) (u : G.Dual) (x : V i) :
      Y.action u (DirectSum.lof K ι V i x) ∈ (DirectSum.lof K ι V i).range := by
    obtain ⟨x,rfl⟩ := surj i x
    obtain ⟨h,he⟩ := ind i x u
    exact ⟨_,he.symm⟩
  choose Q hQ using fun i => induce Y (DirectSum.lof K ι V i) (insert_injective V i) (t i)
  refine ⟨W,Q,fun i => (intertwines_test _ _ _).mp (hW i),?_,
    directAction_of_insert V Y Q (fun i => (intertwines_test _ _ _).mp (hQ i))⟩
  intro i
  apply (intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  apply insert_injective (K := K) V i
  rw [← (Bar.FiniteGroup.intertwines_all _ _ _).mp (hQ i) u]
  obtain ⟨h,he⟩ := ind i x u
  rw [he]
  exact congrArg (DirectSum.lof K ι V i) (congrArg (p i) (Subtype.ext
    ((Bar.FiniteGroup.intertwines_all _ _ _).mp (hW i) u x)))

end Representation
end CharTwo.AffineGroup
