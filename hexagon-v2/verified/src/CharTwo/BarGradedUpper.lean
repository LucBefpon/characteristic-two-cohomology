import CharTwo.BarGradedRestrict
import CharTwo.BarGradedAction

/-!
# Rational torus action on the semigroup algebra of U-invariants

Every monomial transforms by the corresponding character on the whole
torus scheme. The embedding into the original algebra is the inverse of
the upper isomorphism followed by the inclusion of the scheme invariants.
-/

noncomputable section

open scoped TensorProduct
open AddMonoidAlgebra

namespace CharTwo.AffineGroup.Flag.Data.SchemeUpperIso

variable {K A B S : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction B}
    (e : d.SchemeUpperIso X)

def embedding : AddMonoidAlgebra K d.Λ →ₐ[K] B :=
  (d.upperInvariants X).val.comp e.equiv.symm.toAlgHom

omit [Infinite K] in
theorem embedding_injective : Function.Injective e.embedding :=
  Subtype.val_injective.comp e.equiv.symm.injective

omit [Infinite K] in
theorem embedding_upper (x : AddMonoidAlgebra K d.Λ) (p : B →ₐ[K] S)
    (u : d.upperScheme.Point S) :
    X.point p (d.upperInclusion.point u) (e.embedding x) = p (e.embedding x) :=
  (e.equiv.symm x).property S p u

theorem embedding_weight (i : d.Λ) (c : K) :
    e.embedding (single i c) ∈ d.weight X.rep i.val := by
  apply (d.weight_test X.rep _ _).mpr
  apply (e.weight i.val (e.equiv.symm (single i c))).mpr
  intro j h
  rw [AlgEquiv.apply_symm_apply,coeff_single,Finsupp.single_eq_of_ne (show j ≠ i from fun he => h (congrArg Subtype.val he))]

theorem embedding_coaction (i : d.Λ) (c : K) :
    (X.alongHom (Hull.incl F.T.τ.range)).ρ (e.embedding (single i c)) =
      e.embedding (single i c) ⊗ₜ[K] F.T.characterCoord i.val := by
  rw [X.alongHull]
  exact (d.weight_coaction X.rep _ _).mp (e.embedding_weight i c)

theorem embedding_action (i : d.Λ) (c : K) (u : (Hull.scheme F.T.τ.range).Dual) :
    (X.alongHom (Hull.incl F.T.τ.range)).rep.action u (e.embedding (single i c)) =
      u.lin (F.T.characterCoord i.val) • e.embedding (single i c) := by
  change Bar.FiniteGroup.slice u.lin ((X.alongHom _).ρ _) = _
  rw [e.embedding_coaction, Bar.FiniteGroup.slice_simple]

theorem monomialAction_exists :
    ∃ Y : (Hull.scheme F.T.τ.range).AlgebraAction (AddMonoidAlgebra K d.Λ),
      Y.Equivariant (X.alongHom (Hull.incl F.T.τ.range)) e.embedding := by
  apply AlgebraAction.exists_of_injective _ _ e.embedding_injective
  intro u x
  rw [← sum_coeff_single x,Finsupp.sum,map_sum,map_sum]
  apply Subalgebra.sum_mem
  intro i _
  rw [e.embedding_action]
  exact ⟨_,map_smul e.embedding _ _⟩

def monomialAction : (Hull.scheme F.T.τ.range).AlgebraAction (AddMonoidAlgebra K d.Λ) :=
  e.monomialAction_exists.choose

theorem monomialAction_embedding :
    e.monomialAction.Equivariant (X.alongHom (Hull.incl F.T.τ.range)) e.embedding :=
  e.monomialAction_exists.choose_spec

theorem monomialAction_single (i : d.Λ) (c : K) :
    e.monomialAction.ρ (single i c) = single i c ⊗ₜ[K] F.T.characterCoord i.val := by
  apply Bar.FiniteGroup.slice_ext_right
  intro v
  let u := Dual.ofLin (Hull.scheme F.T.τ.range) v
  rw [Bar.FiniteGroup.slice_simple]
  change e.monomialAction.rep.action u _ = _
  apply e.embedding_injective
  rw [← AlgebraAction.Equivariant.on_rep e.monomialAction_embedding,e.embedding_action,map_smul]
  rfl

theorem monomialAction_test (i : d.Λ) (c : K) (s : S) (t : (Hull.scheme F.T.τ.range).Point S) :
    e.monomialAction.rep.onTest S t (s ⊗ₜ[K] single i c) =
      (s * ((F.T.characterCoord_groupLike i.val).character S t : S)) ⊗ₜ[K] single i c := by
  rw [Representation.onTest_tmul]
  change s • Representation.specialize t.eval.toLinearMap (e.monomialAction.ρ _) = _
  rw [e.monomialAction_single,Representation.specialize_tmul,TensorProduct.smul_tmul',smul_eq_mul]
  rfl

def upperAction : (Hull.scheme F.T.τ.range).AlgebraAction (d.upperInvariants X) :=
  e.monomialAction.alongEquiv e.equiv

theorem upperAction_equivariant : e.upperAction.Equivariant e.monomialAction e.equiv.toAlgHom :=
  e.monomialAction.alongEquiv_equivariant _

theorem upperAction_val :
    e.upperAction.Equivariant (X.alongHom (Hull.incl F.T.τ.range)) (d.upperInvariants X).val := by
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  have emb (y : d.upperInvariants X) : e.embedding (e.equiv y) = y.val :=
    congrArg Subtype.val (e.equiv.symm_apply_apply y)
  change (X.alongHom _).rep.action u x.val = (e.upperAction.rep.action u x).val
  rw [←emb x,AlgebraAction.Equivariant.on_rep e.monomialAction_embedding,
    ← e.monomialAction.alongEquiv_action e.equiv,emb]
  rfl

theorem monomialAction_unique
    {Y : (Hull.scheme F.T.τ.range).AlgebraAction (AddMonoidAlgebra K d.Λ)}
    (h : ∀ i c, Y.ρ (single i c) = single i c ⊗ₜ[K] F.T.characterCoord i.val) :
    Y.ρ = e.monomialAction.ρ := by
  apply AlgHom.ext
  intro x
  rw [← sum_coeff_single x,Finsupp.sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => (h _ _).trans (e.monomialAction_single _ _).symm

end CharTwo.AffineGroup.Flag.Data.SchemeUpperIso
