import CharTwo.VertexSymmetricDerived

/-!
# Rationality on the literal subquotients

For both filtrations, the inclusion of a filtration level, projection
onto the quotient, comparison and inclusion of the homogeneous subspace
all commute with the actions after every extension to a test algebra.
-/

namespace CharTwo.AffineGroup
open Symbol Bar.FiniteGroup
noncomputable section
set_option autoImplicit false

variable {K A M N R : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {G : AffineGroup K A}

namespace Representation

/-- A comparison of a quotient with a stable subspace, including both
arrows defining the subquotient action. -/
structure SubquotientMap (V : G.Representation M) (W : G.Representation N)
    (P : Submodule K M) (Q : Submodule K P) (T : Submodule K N)
    (e : (↥P ⧸ Q) ≃ₗ[K] T) where
  level : G.Representation P
  layer : G.Representation (↥P ⧸ Q)
  part : G.Representation T
  inclusion : level.TestMap V P.subtype
  projection : level.TestMap layer Q.mkQ
  comparison : layer.TestMap part e.toLinearMap
  inverse : part.TestMap layer e.symm.toLinearMap
  image : part.TestMap W T.subtype

theorem subquotientMap (V : G.Representation M) (W : G.Representation N)
    (P : Submodule K M) (Q : Submodule K P) (T : Submodule K N)
    (e : (↥P ⧸ Q) ≃ₗ[K] T)
    (h : ∀ u : G.Dual, ∀ x : P, ∃ y : P, V.action u x.val = y.val ∧
      W.action u (e (Q.mkQ x)).val = (e (Q.mkQ y)).val) :
    Nonempty (SubquotientMap V W P Q T e) := by
  obtain ⟨L,hL⟩ := V.induce P.subtype P.subtype_injective (fun u x => by
    obtain ⟨y,hy,_⟩ := h u x
    exact ⟨y,hy.symm⟩)
  obtain ⟨C,hC⟩ := W.induce T.subtype T.subtype_injective (fun u t => by
    obtain ⟨z,rfl⟩ := e.surjective t
    obtain ⟨x,rfl⟩ := Q.mkQ_surjective z
    obtain ⟨y,_,hy⟩ := h u x
    exact ⟨_,hy.symm⟩)
  obtain ⟨J,hJ⟩ := C.induce e.toLinearMap e.injective (fun _ _ => e.surjective _)
  have hi (u : G.Dual) (z : T) :
      J.action u (e.symm z) = e.symm (C.action u z) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((intertwines_all _ _ _).mp hJ u _).symm.trans
      (congrArg (C.action u) (e.apply_symm_apply _))
  refine ⟨⟨L,J,C,(intertwines_test _ _ _).mp hL,?_,(intertwines_test _ _ _).mp hJ,
    (intertwines_test _ _ _).mp ((intertwines_all _ _ _).mpr hi),
    (intertwines_test _ _ _).mp hC⟩⟩
  apply (intertwines_test _ _ _).mp
  apply (intertwines_all _ _ _).mpr
  intro u x
  obtain ⟨y,h₁,h₂⟩ := h u x
  have hy : L.action u x = y :=
    Subtype.ext (((intertwines_all _ _ _).mp hL u x).symm.trans h₁)
  rw [hy]
  apply e.injective
  apply Subtype.ext
  exact (congrArg Subtype.val ((intertwines_all _ _ _).mp hJ u (Q.mkQ x)).symm).trans
    (((intertwines_all _ _ _).mp hC u _).symm.trans h₂)

end Representation

namespace Cochains
variable [CharP K 2] [Algebra.FiniteType K A] [CommRing R] [Algebra K R]
    (U : G.Cochains R)

/-- Identity-ideal powers under conjugation and the adjoint action on
the symmetric power. -/
theorem initialIso_rational (s : G.Smooth) (q : ℕ) :
    Nonempty (Representation.SubquotientMap G.conjugation.rep U.adjoint.rep
      (levelSpace K (adic G.m) q) (nextSpace K (adic G.m) q) (U.part q) (U.initialIso s q)) := by
  apply Representation.subquotientMap
  intro u x
  refine ⟨⟨_,G.conjugation_filtered s x.property u⟩,rfl,?_⟩
  exact U.initial_action s x.property u

/-- Tate order quotients under conjugation and the induced action
on cohomology, including the map on all test algebras. -/
theorem orderSymbol_rational {s : G.Smooth} (e : G.DerivedMaps s) (h : e.Properties)
    (q : ℕ) :
    Nonempty (Representation.SubquotientMap G.tateAction.rep U.cupAction.rep
      (G.orderSpace q) (G.higherOrder q) (U.degree q) (U.orderSymbol e h q)) := by
  apply Representation.subquotientMap
  intro u x
  obtain ⟨X,hX,hs⟩ := U.symbols_rational e h
  obtain ⟨hy,he⟩ := hX q x.val (G.orderSpace_mem.mp x.property) u
  refine ⟨⟨_,G.orderSpace_mem.mpr hy⟩,rfl,?_⟩
  exact (AlgebraAction.Equivariant.on_rep hs.forward u
    (term G.F q x.val (G.orderSpace_mem.mp x.property))).trans (congrArg (U.symbols e) he)

end Cochains
end
end CharTwo.AffineGroup
