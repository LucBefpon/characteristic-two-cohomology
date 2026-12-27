import CharTwo.YonedaRealization

/-!
# Uniqueness and naturality of the three equivalences

This interface names the injective-resolution algebra directly. The
three maps are determined by their values on representatives. No
naturality or equivariance is assumed in the definition.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Bar.Yoneda Bar.Yoneda.Extension Symbol Frontier.Tate

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {G : AffineGroup K A} {J : AffineGroup K B}
  {p q : ℕ}
attribute [local instance] finite_first finite_dist

/-- The three isomorphisms specified solely by their formulas. -/
structure DerivedMaps (G : AffineGroup K A) (s : G.Smooth) where
  cup : G.FirstExt ≃ₐ[K] (G.coneAction s).firstInvariants
  tate : G.T ≃ₐ[K] (G.involutionAction s).firstInvariants
  symbol : G.GrT ≃ₐ[K] G.FirstExt
  cycle : ∀ z : G.polyD.cycles,
    (cup (G.extComparison.symm (G.polyD.cls z))).val = G.polyD.restrict z.val
  fixed : ∀ a : fixedRing G.σ.toRingHom,
    (tate (Symbol.cls G.σ.toRingHom a)).val = Inversion.restrict G.σ a.val
  initial : ∀ q (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
    G.extComparison (symbol (G.fixedSymbol a ha)) = G.polyD.cls (G.initialCycle s a ha)

namespace Reductive
variable (h : G.Reductive)

/-- Existence over the ground field, without any choices of root data. -/
def maps : G.DerivedMaps h.smooth :=
  ⟨h.extEvaluation,h.tateEvaluation,h.extSymbol,h.extEvaluation_cycle,h.tateEvaluation_fixed,
    h.extSymbol_formula⟩

theorem maps_unique (e : G.DerivedMaps h.smooth) : e = h.maps := by
  have hc : e.cup = h.extEvaluation := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := G.extComparison.symm.surjective x
    obtain ⟨z,rfl⟩ := G.polyD.cls_surjective y
    exact Subtype.ext ((e.cycle z).trans (h.extEvaluation_cycle z).symm)
  have ht : e.tate = h.tateEvaluation := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨a,rfl⟩ := Symbol.cls_surjective _ x
    exact Subtype.ext ((e.fixed a).trans (h.tateEvaluation_fixed a).symm)
  have hs := h.extSymbol_unique e.symbol e.initial
  cases e
  dsimp only at hc ht hs
  subst_vars
  rfl

theorem unique_maps : ∃! _ : G.DerivedMaps h.smooth, True :=
  ⟨h.maps,trivial,fun e _ => h.maps_unique e⟩

end Reductive

/-- Pullbacks use restriction of derived endomorphisms, of functions
and of the filtered ring. -/
structure DerivedNatural {s : G.Smooth} {t : J.Smooth} (f : G.Hom J)
    (e : G.DerivedMaps s) (d : J.DerivedMaps t) : Prop where
  cup : ∀ x, e.cup (f.pullExt x) = f.pullNFirst s t (d.cup x)
  tate : ∀ x, e.tate (f.pullT x) = f.pullIFirst s t (d.tate x)
  symbol : ∀ x, e.symbol (f.pullGrT x) = f.pullExt (d.symbol x)
  sequence : ∀ {q} (x : Extension J.aug q),
    f.pullExt (J.extensionClass q x.project).val =
      (G.extensionClass q (x.restrict f.first.dual f.first.dual_aug).project).val

theorem derivedNatural (h : G.Reductive) (k : J.Reductive) (f : G.Hom J)
    (e : G.DerivedMaps h.smooth) (d : J.DerivedMaps k.smooth) :
    DerivedNatural f e d := by
  rw [h.maps_unique e,k.maps_unique d]
  exact ⟨h.extEvaluation_natural k f,h.tateEvaluation_natural k f,h.extSymbol_natural k f,
    fun x => f.pullExt_sequence x⟩

end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.Reductive.unique_maps
#print axioms CharTwo.AffineGroup.derivedNatural
