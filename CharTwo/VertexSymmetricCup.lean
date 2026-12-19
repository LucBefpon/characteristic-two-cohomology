import CharTwo.VertexSymmetricAdjoint

/-!
# Cohomology and the injective-resolution comparison under change of model

The resulting action is induced by the adjoint action on cocycles.
The identification with self-Ext preserves degrees, multiplication
and the rational group action over arbitrary test rings.
-/

namespace CharTwo
noncomputable section
set_option autoImplicit false

namespace Local.ChainEquiv
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {D : Differential K R} {E : Differential K S} (u : ChainEquiv D E)

def cycleEquiv : D.cycles ≃ₐ[K] E.cycles :=
  AlgEquiv.ofAlgHom u.mapCycles u.symm.mapCycles
    (AlgHom.ext fun z => Subtype.ext (u.e.apply_symm_apply z.val))
    (AlgHom.ext fun z => Subtype.ext (u.e.symm_apply_apply z.val))

end Local.ChainEquiv

namespace AffineGroup.Cochains
variable {K A B R S : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] {H : AffineGroup K B}
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (U : G.Cochains R)

def cycleAction : G.AlgebraAction U.D.cycles := G.cycleAction.reexpress U.chain.cycleEquiv

def cupAction : G.AlgebraAction U.D.H := G.cupAction.reexpress U.fromCup

theorem fromCycles_action (u : G.Dual) (z : G.polyD.cycles) :
    U.cycleAction.rep.action u (U.chain.mapCycles z) =
      U.chain.mapCycles (G.cycleAction.rep.action u z) :=
  G.cycleAction.reexpress_action U.chain.cycleEquiv u z

theorem cycle_action_val (u : G.Dual) (z : U.D.cycles) :
    (U.cycleAction.rep.action u z).val = U.adjoint.rep.action u z.val := by
  obtain ⟨a,rfl⟩ := U.chain.cycleEquiv.surjective z
  change (U.cycleAction.rep.action u (U.chain.mapCycles a)).val =
    U.adjoint.rep.action u (U.fromQ a.val)
  rw [fromCycles_action,Local.ChainEquiv.mapCycles_val,G.cycle_action_val,fromQ_action]
  rfl

theorem cycle_equivariant : U.cycleAction.Equivariant U.adjoint U.D.cycles.val :=
  AlgebraAction.equivariant_action.mpr fun u z => (U.cycle_action_val u z).symm

theorem fromCup_action (u : G.Dual) (x : G.H) :
    U.cupAction.rep.action u (U.fromCup x) = U.fromCup (G.cupAction.rep.action u x) :=
  G.cupAction.reexpress_action U.fromCup u x

theorem fromCup_class (z : G.polyD.cycles) :
    U.fromCup (G.cupClass z) = U.D.cls (U.chain.mapCycles z) := by
  change U.fromCohomology (G.comparison (G.cupClass z)) = _
  rw [G.cupClass_compare]
  rfl

theorem cls_action (u : G.Dual) (z : U.D.cycles) :
    U.cupAction.rep.action u (U.D.cls z) = U.D.cls (U.cycleAction.rep.action u z) := by
  obtain ⟨a,rfl⟩ := U.chain.cycleEquiv.surjective z
  change U.cupAction.rep.action u (U.D.cls (U.chain.mapCycles a)) =
    U.D.cls (U.cycleAction.rep.action u (U.chain.mapCycles a))
  rw [← fromCup_class,fromCup_action,G.cup_action_cls,fromCup_class,fromCycles_action]

theorem cls_equivariant : U.cycleAction.Equivariant U.cupAction U.D.cls :=
  AlgebraAction.equivariant_action.mpr U.cls_action

theorem eval_equivariant (s : G.Smooth) :
    U.cupAction.Equivariant (U.coneAction s) U.D.eval := by
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  obtain ⟨a,rfl⟩ := U.D.cls_surjective x
  rw [cls_action,U.D.eval_cls,U.D.eval_cls,cycle_action_val]
  exact AlgebraAction.Equivariant.on_rep (U.restrict_equivariant s) u a.val

theorem cup_change (V : G.Cochains S) :
    U.cupAction.Equivariant V.cupAction (U.changeChain V).cohomology.toAlgHom := by
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  obtain ⟨z,rfl⟩ := U.D.cls_surjective x
  rw [AlgEquiv.coe_toAlgHom, Local.ChainEquiv.cohomology_cls,cls_action,cls_action,
    Local.ChainEquiv.cohomology_cls]
  apply congrArg V.D.cls
  apply Subtype.ext
  rw [cycle_action_val,Local.ChainEquiv.mapCycles_val,Local.ChainEquiv.mapCycles_val,
    cycle_action_val]
  exact AlgebraAction.Equivariant.on_rep (U.adjoint_change V) u z.val

/-- The comparison from first-kernel self-Ext, in arbitrary coordinates. -/
def fromExt : G.FirstExt ≃ₐ[K] U.D.H := G.extComparison.trans U.fromCohomology

theorem fromExt_apply (x : G.FirstExt) : U.fromExt x = U.fromCohomology (G.extComparison x) :=
  rfl

theorem fromExt_bar (x : G.H) : U.fromExt (G.barExt x) = U.fromCup x :=
  congrArg U.fromCup (G.barExt.symm_apply_apply x)

theorem fromExt_mem (q : ℕ) (x : G.FirstExt) :
    U.fromExt x ∈ U.degree q ↔ x ∈ G.FirstExtq q := by
  obtain ⟨b,rfl⟩ := G.barExt.surjective x
  rw [fromExt_bar, fromCup_mem, G.barExt_mem_iff]

theorem fromExt_equivariant : G.extAction.Equivariant U.cupAction U.fromExt.toAlgHom := by
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  obtain ⟨b,rfl⟩ := G.barExt.surjective x
  rw [AlgEquiv.coe_toAlgHom,fromExt_bar,fromCup_action,G.ext_action,fromExt_bar]

theorem change_fromCohomology (V : G.Cochains S) (x : G.polyD.H) :
    (U.changeChain V).cohomology (U.fromCohomology x) = V.fromCohomology x := by
  obtain ⟨z,rfl⟩ := G.polyD.cls_surjective x
  exact congrArg V.D.cls (Subtype.ext (G.polynomialModel.change_change U V z.val))

theorem change_fromExt (V : G.Cochains S) (x : G.FirstExt) :
    (U.changeChain V).cohomology (U.fromExt x) = V.fromExt x :=
  U.change_fromCohomology V (G.extComparison x)

variable [Algebra.FiniteType K B] (V : H.Cochains S) (f : G.Hom H)

theorem pull_fromCup (x : H.H) :
    U.pullCohomology V f (V.fromCup x) = U.fromCup (f.pullH x) := by
  change U.pullCohomology V f (V.fromCohomology (H.comparison x)) =
    U.fromCohomology (G.comparison _)
  rw [pull_fromCohomology, f.comparison_natural]

theorem pull_fromExt (x : H.FirstExt) :
    U.pullCohomology V f (V.fromExt x) = U.fromExt (f.pullExt x) := by
  obtain ⟨b,rfl⟩ := H.barExt.surjective x
  rw [f.pullExt_barExt,fromExt_bar,fromExt_bar,pull_fromCup]

theorem pull_cls (z : V.D.cycles) :
    U.pullCohomology V f (V.D.cls z) =
      U.D.cls (V.D.mapCycles U.D (U.pull V f) (U.D_pull V f) z) := rfl

theorem cup_over : U.cupAction.Over V.cupAction f (U.pullCohomology V f) := by
  apply AlgebraAction.over_action.mpr
  intro u x
  obtain ⟨z,rfl⟩ := V.D.cls_surjective x
  rw [pull_cls,cls_action,cls_action,pull_cls]
  apply congrArg U.D.cls
  apply Subtype.ext
  rw [cycle_action_val]
  change U.adjoint.rep.action u (U.pull V f z.val) =
    U.pull V f (V.cycleAction.rep.action (f.dual u) z).val
  rw [cycle_action_val, AlgebraAction.over_action.mp (U.adjoint_over V f)]

end AffineGroup.Cochains
end
end CharTwo
