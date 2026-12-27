import CharTwo.VertexInducedAction
import CharTwo.BarHeightRational

/-!
# Actions on the terms of the height comparison

The induced coaction of the height-graded algebra intertwines the
quotient maps out of each filtration stage. Both inclusion and
projection of each summand in the Cartan algebra intertwine the
actual induced coaction. Thus the coefficient formula for translation
holds for sections and group elements over every test algebra.
-/
namespace CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B S : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {X : G.AlgebraAction B} {Z : G.AlgebraAction d.Cartan}
    (hd : G.separating)

namespace Translates
variable (h : d.Translates Z)
include h

theorem component (i : d.Λ) :
    Z.rep.Intertwines (Induced.rep hd d.weights i.val) (d.cartanFamily.component i) := by
  apply (Representation.intertwines_points hd _ _ _).mpr
  intro g x
  rw [Induced.onPoints,Z.act_rep]
  apply Subtype.ext
  exact funext fun y => (h g x i y).symm

theorem incl (i : d.Λ) :
    (Induced.rep hd d.weights i.val).Intertwines Z.rep (d.cartanFamily.incl i) := by
  apply (Representation.intertwines_points hd _ _ _).mpr
  intro g x
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  apply congrArg Subtype.val (show d.cartanFamily.component j _ = d.cartanFamily.component j _ from ?_)
  erw [←(Representation.intertwines_points hd _ _ _).mp (h.component hd j)]
  by_cases e : j = i
  · subst j
    erw [IndexedAlgebra.component_incl,IndexedAlgebra.component_incl]
  erw [d.cartanFamily.component_other e,d.cartanFamily.component_other e,map_zero]
  rfl

theorem onTest (i : d.Λ) (g y : G.Point S) (x : S ⊗[K] d.Cartan) :
    Induced.value hd d.weights i.val y
        ((d.cartanFamily.component i).baseChange S (Z.rep.onTest S g x)) =
      Induced.value hd d.weights i.val (g⁻¹*y) ((d.cartanFamily.component i).baseChange S x) := by
  erw [←(Representation.intertwines_test _ _ _).mp (h.component hd i) S g x,
    Induced.onTest]
  rfl

end Translates

namespace HeightIso
variable (e : d.HeightIso X)

theorem term {Y : G.AlgebraAction (d.GrW X)}
    (h : (d.heightFiltration X).Induced X Y) (m : ℤ) :
    ∃ V : G.Representation ((d.heightFiltration X).space m),
      V.Intertwines X.rep ((d.heightFiltration X).space m).subtype ∧
      V.Intertwines Y.rep ((d.heightFiltration X).term m) := by
  let J := d.heightFiltration X
  obtain ⟨V,hV⟩ := Representation.induce X.rep (J.space m).subtype
    (J.space m).subtype_injective (fun u x => by
      rw [Submodule.range_subtype]
      exact (h m x u).choose)
  refine ⟨V,hV,(Bar.FiniteGroup.intertwines_all _ _ _).mpr fun u x => ?_⟩
  obtain ⟨_,hx⟩ := h m x u
  exact hx.trans (congrArg (J.term m) (Subtype.ext
    ((Bar.FiniteGroup.intertwines_all _ _ _).mp hV u x)))

/-- A single choice of algebra coactions with all term and summand
maps morphisms of rational modules. -/
theorem test :
    ∃ (Y : G.AlgebraAction (d.GrW X)) (Z : G.AlgebraAction d.Cartan),
      (d.heightFiltration X).Induced X Y ∧ d.Translates Z ∧
      Y.Equivariant Z e.equiv.toAlgHom ∧
      Representation.TestMap Y.rep Z.rep e.equiv.toLinearMap ∧
      (∀ m, ∃ V : G.Representation ((d.heightFiltration X).space m),
        Representation.TestMap V X.rep ((d.heightFiltration X).space m).subtype ∧
        Representation.TestMap V Y.rep ((d.heightFiltration X).term m)) ∧
      (∀ i : d.Λ,
        Representation.TestMap (Induced.rep hd d.weights i.val) Z.rep (d.cartanFamily.incl i) ∧
        Representation.TestMap Z.rep (Induced.rep hd d.weights i.val) (d.cartanFamily.component i)) := by
  obtain ⟨Y,Z,hY,hZ,he⟩ := e.rational hd
  refine ⟨Y,Z,hY,hZ,he,(Representation.intertwines_test _ _ _).mp
    ((Bar.FiniteGroup.intertwines_all _ _ _).mpr (AlgebraAction.Equivariant.on_rep (X := Y) (Y := Z) (f := e.equiv.toAlgHom) he)),
    fun m => ?_,fun i => ⟨(Representation.intertwines_test _ _ _).mp (hZ.incl hd i),
      (Representation.intertwines_test _ _ _).mp (hZ.component hd i)⟩⟩
  obtain ⟨V,hi,ht⟩ := term hY m
  exact ⟨V,(Representation.intertwines_test _ _ _).mp hi,
    (Representation.intertwines_test _ _ _).mp ht⟩

end HeightIso
end
end CharTwo.AffineGroup.Flag.Data
