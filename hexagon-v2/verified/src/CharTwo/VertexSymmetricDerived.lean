import CharTwo.VertexSymmetricCup
import CharTwo.DerivedProperties

/-!
# Representative formulas for every realization of the symmetric algebra

This file takes the very maps used in the theorem statement. The
self-Ext object, the Tate quotient, the order condition and the
associated graded remain unchanged.
-/

namespace CharTwo.AffineGroup.Cochains
open Symbol Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K A B R S : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] {H : AffineGroup K B}
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (U : G.Cochains R) {s : G.Smooth}

def fromFirst (s : G.Smooth) :
    (G.coneAction s).firstInvariants ≃ₐ[K] (U.coneAction s).firstInvariants where
  toFun x := ⟨U.fromCone x.val,AlgebraAction.Equivariant.on_first
    (U.fromCone_equivariant s) x.property⟩
  invFun x := ⟨U.fromCone.symm x.val,AlgebraAction.Equivariant.on_first
    (AlgebraAction.Equivariant.reverse (U.fromCone_equivariant s)) x.property⟩
  left_inv x := Subtype.ext (U.fromCone.symm_apply_apply x.val)
  right_inv x := Subtype.ext (U.fromCone.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add U.fromCone x.val y.val)
  map_mul' x y := Subtype.ext (map_mul U.fromCone x.val y.val)
  commutes' c := Subtype.ext (U.fromCone.commutes c)

variable (e : G.DerivedMaps s)

/-- The same evaluation, expressed in the intrinsic cone coordinates. -/
def evaluate : G.FirstExt ≃ₐ[K] (U.coneAction s).firstInvariants :=
  e.cup.trans (U.fromFirst s)

theorem evaluate_val (x : G.FirstExt) :
    (U.evaluate e x).val = U.fromCone (e.cup x).val := rfl

theorem evaluate_apply (x : G.FirstExt) :
    (U.evaluate e x).val = U.D.eval (U.fromExt x) := by
  rw [evaluate_val,fromExt_apply,← fromCone_eval]
  apply congrArg U.fromCone
  obtain ⟨y,rfl⟩ := G.extComparison.symm.surjective x
  obtain ⟨z,rfl⟩ := G.polyD.cls_surjective y
  rw [e.cycle,AlgEquiv.apply_symm_apply,G.polyD.eval_cls]

theorem evaluate_cycle (z : U.D.cycles) :
    (U.evaluate e (U.fromExt.symm (U.D.cls z))).val = U.D.restrict z.val := by
  rw [evaluate_apply,AlgEquiv.apply_symm_apply,U.D.eval_cls]

theorem evaluate_degree (h : e.Properties) (q : ℕ) (x : G.FirstExt) :
    (U.evaluate e x).val ∈ U.coneDegree q ↔ x ∈ G.FirstExtq q :=
  (U.fromCone_mem _ _).trans (h.cup_graded _ _)

theorem evaluate_rational :
    ∃ Y : G.AlgebraAction (U.coneAction s).firstInvariants,
      Y.Equivariant (U.coneAction s) (U.coneAction s).firstInvariants.val ∧
        RationalIso G.extAction Y (U.evaluate e) := by
  refine ⟨G.extAction.reexpress (U.evaluate e), ?_,
    rationalIso_of_equivariant (G.extAction.reexpress_equivariant _)⟩
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  obtain ⟨z,rfl⟩ := (U.evaluate e).surjective x
  change (U.coneAction s).rep.action u (U.evaluate e z).val = _
  rw [AlgebraAction.reexpress_action]
  change _ = (U.evaluate e (G.extAction.rep.action u z)).val
  rw [evaluate_apply, evaluate_apply, AlgebraAction.Equivariant.on_rep (U.eval_equivariant s)]
  exact congrArg U.D.eval (AlgebraAction.Equivariant.on_rep U.fromExt_equivariant u z)

/-- The isomorphism of graded algebras to the cohomology of this model. -/
def symbols : G.GrT ≃ₐ[K] U.D.H := e.symbol.trans U.fromExt

theorem symbols_initial {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    U.symbols e (G.fixedSymbol a ha) = U.D.cls (U.initialCycle s a ha) :=
  congrArg U.fromCohomology (e.initial q a ha)

theorem symbols_degree (h : e.Properties) (q : ℕ) (x : G.GrT) :
    U.symbols e x ∈ U.degree q ↔ x ∈ grade K G.F q :=
  (U.fromExt_mem q _).trans (h.symbol_graded q _)

theorem symbols_rational (h : e.Properties) :
    ∃ X : G.AlgebraAction G.GrT, G.InducedGrAction X ∧ RationalIso X U.cupAction (U.symbols e) := by
  obtain ⟨X,hX,he⟩ := h.symbol_rational
  refine ⟨X,hX,rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr ?_)⟩
  intro u x
  have h' := AlgebraAction.Equivariant.on_rep U.fromExt_equivariant u (e.symbol x)
  exact h'.trans (congrArg U.fromExt (AlgebraAction.Equivariant.on_rep he.forward u x))

/-- The literal order quotient mapped to the symmetric cohomology piece. -/
def orderSymbol (h : e.Properties) (q : ℕ) : G.orderQuotient q ≃ₗ[K] U.degree q :=
  (G.orderEquiv q).trans ((U.symbols e).toLinearEquiv.ofSubmodules _ _
    (gradedEquiv_image _ _ (U.symbols_degree e h q)))

theorem orderSymbol_class (h : e.Properties) {q : ℕ}
    (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    (U.orderSymbol e h q (G.orderClass q (Symbol.cls _ a)
      (G.orderSpace_mem.mpr (cls_mem_F ha)))).val = U.D.cls (U.initialCycle s a ha) :=
  U.symbols_initial e a ha

theorem symbols_unique (f : G.GrT →ₐ[K] U.D.H)
    (hf : ∀ q (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
      f (G.fixedSymbol a ha) = U.D.cls (U.initialCycle s a ha)) :
    f = (U.symbols e).toAlgHom := by
  apply AlgHom.ext
  intro x
  induction x using gr_induction G.F with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | hom q b hb =>
    obtain ⟨a,ha,rfl⟩ := mem_F.mp hb
    exact (hf q a ha).trans (U.symbols_initial e a ha).symm

theorem evaluate_change (V : G.Cochains S) (x : G.FirstExt) :
    (U.changeChain V).cone (U.evaluate e x).val = (V.evaluate e x).val := by
  rw [evaluate_apply,evaluate_apply,Local.ChainEquiv.cone_eval,change_fromExt]

theorem symbols_change (V : G.Cochains S) (x : G.GrT) :
    (U.changeChain V).cohomology (U.symbols e x) = V.symbols e x :=
  U.change_fromExt V (e.symbol x)

theorem transfer_criterion (r : G.Reductive) {q : ℕ} (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) :
    U.D.cls (U.initialCycle r.smooth a ha) = 0 ↔
      ∃ b : A, a.val + (b + G.σ b) ∈ G.m ^ (q+1) :=
  (map_eq_zero_iff U.fromCohomology U.fromCohomology.injective).trans
    (r.transfer_criterion q a ha)

attribute [local instance] finite_first finite_dist

theorem extensionSymbol_iff {q : ℕ} (x : Bar.Yoneda.Extension G.aug q)
    (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.ExtensionSymbol s x a ha ↔
    U.fromExt (G.extensionClass q x.project).val = U.D.cls (U.initialCycle s a ha) :=
  U.fromCohomology.injective.eq_iff.symm

variable [Algebra.FiniteType K B] {t : H.Smooth}
    (V : H.Cochains S) (d : H.DerivedMaps t) (f : G.Hom H)

theorem evaluate_natural (x : H.FirstExt) :
    (U.evaluate e (f.pullExt x)).val = U.pullCone V f (V.evaluate d x).val := by
  rw [evaluate_apply,evaluate_apply,pull_eval,pull_fromExt]

theorem symbols_natural (hn : DerivedNatural f e d) (x : H.GrT) :
    U.symbols e (f.pullGrT x) = U.pullCohomology V f (V.symbols d x) := by
  rw [symbols,symbols,AlgEquiv.trans_apply,AlgEquiv.trans_apply,hn.symbol,pull_fromExt]

end
end CharTwo.AffineGroup.Cochains
