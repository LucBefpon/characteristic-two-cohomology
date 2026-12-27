import CharTwo.VertexSymmetricRational

/-!
# Changing the symmetric algebra in the three representative formulas

The equivalence here compares the *data* of the manuscript maps in
both directions before any uniqueness, grading, naturality or rationality
claim. In particular replacing polynomial coordinates by any algebra
satisfying the universal property imposes exactly the same constraints.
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

/-- The formulas of `DerivedMaps` with an arbitrary symmetric algebra. -/
structure Maps (s : G.Smooth) where
  cup : G.FirstExt ≃ₐ[K] (U.coneAction s).firstInvariants
  tate : G.T ≃ₐ[K] (G.involutionAction s).firstInvariants
  symbol : G.GrT ≃ₐ[K] G.FirstExt
  cycle : ∀ z : U.D.cycles,
    (cup (U.fromExt.symm (U.D.cls z))).val = U.D.restrict z.val
  fixed : ∀ a : fixedRing G.σ.toRingHom,
    (tate (Symbol.cls G.σ.toRingHom a)).val = Inversion.restrict G.σ a.val
  initial : ∀ q (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
    U.fromExt (symbol (G.fixedSymbol a ha)) = U.D.cls (U.initialCycle s a ha)

def express (e : G.DerivedMaps s) : U.Maps s :=
  ⟨U.evaluate e,e.tate,e.symbol,U.evaluate_cycle e,e.fixed,fun _ a ha => U.symbols_initial e a ha⟩

def recover (e : U.Maps s) : G.DerivedMaps s where
  cup := e.cup.trans (U.fromFirst s).symm
  tate := e.tate
  symbol := e.symbol
  cycle z := by
    have hz : U.fromExt.symm (U.D.cls (U.chain.mapCycles z)) =
        G.extComparison.symm (G.polyD.cls z) := by
      apply U.fromExt.injective
      rw [AlgEquiv.apply_symm_apply,fromExt_apply,AlgEquiv.apply_symm_apply]
      rfl
    have h := e.cycle (U.chain.mapCycles z)
    rw [hz] at h
    exact (congrArg U.fromCone.symm h).trans
      ((congrArg U.fromCone.symm (U.fromCone_restrict z.val).symm).trans
        (U.fromCone.symm_apply_apply _))
  fixed := e.fixed
  initial q a ha := U.fromCohomology.injective (e.initial q a ha)

theorem recover_express (e : G.DerivedMaps s) : U.recover (U.express e) = e := by
  have he : (U.recover (U.express e)).cup = e.cup := by
    apply AlgEquiv.ext
    intro x
    exact (U.fromFirst s).symm_apply_apply (e.cup x)
  have ht : (U.recover (U.express e)).tate = e.tate := rfl
  have hs : (U.recover (U.express e)).symbol = e.symbol := rfl
  generalize U.recover (U.express e) = d at *
  cases e
  cases d
  dsimp only at he ht hs
  subst_vars
  rfl

theorem express_recover (e : U.Maps s) : U.express (U.recover e) = e := by
  have he : (U.express (U.recover e)).cup = e.cup := by
    apply AlgEquiv.ext
    intro x
    exact (U.fromFirst s).apply_symm_apply (e.cup x)
  have ht : (U.express (U.recover e)).tate = e.tate := rfl
  have hs : (U.express (U.recover e)).symbol = e.symbol := rfl
  generalize U.express (U.recover e) = d at *
  cases e
  cases d
  dsimp only at he ht hs
  subst_vars
  rfl

def mapsEquiv (s : G.Smooth) : G.DerivedMaps s ≃ U.Maps s :=
  ⟨U.express,U.recover,U.recover_express,U.express_recover⟩

theorem unique_maps (r : G.Reductive) : ∃! _ : U.Maps r.smooth, True :=
  ⟨U.express r.maps,trivial,fun e _ =>
    (U.express_recover e).symm.trans (congrArg U.express (r.maps_unique (U.recover e)))⟩

structure Properties (e : U.Maps s) : Prop where
  cone_lie : (U.coneAction s).firstInvariants = (U.coneAction s).lieInvariants
  involution_lie : (G.involutionAction s).firstInvariants = (G.involutionAction s).lieInvariants
  cup_rational : ∃ Y : G.AlgebraAction (U.coneAction s).firstInvariants,
    Y.Equivariant (U.coneAction s) (U.coneAction s).firstInvariants.val ∧
      RationalIso G.extAction Y e.cup
  tate_rational : ∃ Y : G.AlgebraAction (G.involutionAction s).firstInvariants,
    Y.Equivariant (G.involutionAction s) (G.involutionAction s).firstInvariants.val ∧
      RationalIso G.tateAction Y e.tate
  symbol_rational : ∃ X : G.AlgebraAction G.GrT,
    G.InducedGrAction X ∧ RationalIso X G.extAction e.symbol
  cup_graded : ∀ q x, (e.cup x).val ∈ U.coneDegree q ↔ x ∈ G.FirstExtq q
  symbol_graded : ∀ q x, e.symbol x ∈ G.FirstExtq q ↔ x ∈ grade K G.F q

theorem properties (r : G.Reductive) (e : U.Maps r.smooth) : U.Properties e := by
  obtain ⟨d,rfl⟩ := (U.mapsEquiv r.smooth).surjective e
  have h := r.properties d
  exact ⟨U.cone_invariants _,h.involution_lie,U.evaluate_rational d,h.tate_rational,
    h.symbol_rational,U.evaluate_degree d h,h.symbol_graded⟩

variable [Algebra.FiniteType K B] (V : H.Cochains S) (f : G.Hom H)

/-- Naturality simultaneously in the group and in its symmetric algebra. -/
theorem natural (r : G.Reductive) (t : H.Reductive)
    (e : U.Maps r.smooth) (d : V.Maps t.smooth) :
    (∀ x, (e.cup (f.pullExt x)).val = U.pullCone V f (d.cup x).val) ∧
    (∀ x, e.tate (f.pullT x) = f.pullIFirst r.smooth t.smooth (d.tate x)) ∧
    (∀ x, e.symbol (f.pullGrT x) = f.pullExt (d.symbol x)) := by
  obtain ⟨e',rfl⟩ := (U.mapsEquiv r.smooth).surjective e
  obtain ⟨d',rfl⟩ := (V.mapsEquiv t.smooth).surjective d
  have h := derivedNatural r t f e' d'
  exact ⟨U.evaluate_natural e' V d' f,h.tate,h.symbol⟩

end
end CharTwo.AffineGroup.Cochains
