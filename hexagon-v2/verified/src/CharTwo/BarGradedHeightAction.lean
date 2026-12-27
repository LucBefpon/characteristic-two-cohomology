import CharTwo.BarGradedHeight
import CharTwo.VertexRationalHeight

/-!
# Rational comparison with the direct sum of costandard modules

The coaction on the section sum is the sum of the individual induced
coactions. Translation is verified over all test rings, including those
with nilpotents.
-/

noncomputable section

open scoped DirectSum TensorProduct

namespace CharTwo.AffineGroup.Flag.Data

variable {K A B S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {F : G.Flag} [Infinite K]
    {d : F.Data} {X : G.AlgebraAction B} (hd : G.separating)

def SectionAction (Z : G.AlgebraAction d.SectionSum) : Prop :=
  Representation.DirectAction d.cartanFamily.coefficient Z.rep
    (fun i => Induced.rep hd d.weights i.val)

theorem Translates.direct {Z : G.AlgebraAction d.Cartan} (hZ : d.Translates Z) :
    SectionAction hd (Z.alongEquiv d.sectionEquiv) := by
  apply Representation.directAction_of_insert
  intro i
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  apply d.sectionEquiv.injective
  change d.sectionEquiv ((Z.alongEquiv d.sectionEquiv).rep.action u (d.sectionEntry i x)) =
    d.sectionEquiv (d.sectionEntry i _)
  erw [AlgebraAction.alongEquiv_action,d.sectionEquiv_section,d.sectionEquiv_section]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp (hZ.incl hd i) u x

variable {hd}

theorem SectionAction.unique {Z T : G.AlgebraAction d.SectionSum}
    (h : SectionAction hd Z) (k : SectionAction hd T) : Z.ρ = T.ρ := by
  apply AlgHom.ext
  intro z
  apply Bar.FiniteGroup.slice_ext_right
  intro v
  let u := Dual.ofLin G v
  change Z.rep.action u z = T.rep.action u z
  rw [Representation.DirectAction.lmap h u,Representation.DirectAction.lmap k u]

theorem SectionAction.translate {Z : G.AlgebraAction d.SectionSum}
    (h : SectionAction hd Z) (i : d.Λ) (g y : G.Point S) (z : S ⊗[K] d.SectionSum) :
    Induced.value hd d.weights i.val y
        ((DirectSum.component K d.Λ d.cartanFamily.coefficient i).baseChange S
          (Z.rep.onTest S g z)) =
      Induced.value hd d.weights i.val (g⁻¹*y)
        ((DirectSum.component K d.Λ d.cartanFamily.coefficient i).baseChange S z) := by
  erw [← Representation.DirectAction.project h i S g z, Induced.onTest]

theorem SectionAction.field {Z : G.AlgebraAction d.SectionSum}
    (h : SectionAction hd Z) (g : G.Point K) (z : d.SectionSum) (i : d.Λ) (y : G.Point K) :
    (Z.act g z i).val y = (z i).val (g⁻¹*y) := by
  have ht := (Representation.intertwines_points hd _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (Representation.DirectAction.project h i)) g z
  erw [Induced.onPoints,Z.act_rep] at ht
  exact (congrFun (congrArg Subtype.val ht) y).symm

namespace HeightIso

variable (e : d.HeightIso X) (hd)

/-- Both algebra maps and their inverses intertwine the actions. -/
theorem direct_rational :
    ∃ (Y : G.AlgebraAction (d.HeightSum X)) (Z : G.AlgebraAction d.SectionSum),
      (d.heightFiltration X).StepInduced X Y ∧ SectionAction hd Z ∧
      Y.Equivariant Z e.direct.toAlgHom ∧
      Representation.TestMap Y.rep Z.rep e.direct.toLinearMap ∧
      Representation.TestMap Z.rep Y.rep e.direct.symm.toLinearMap ∧
      Representation.QuotientAction (d.heightFiltration X).stepQuotient
        Y.rep X.rep (d.heightFiltration X).space (d.heightFiltration X).stepClass := by
  obtain ⟨Y,Z,hY,hZ,he⟩ := e.rational hd
  let J := d.heightFiltration X
  let U := Y.alongEquiv J.stepSumEquiv
  let V := Z.alongEquiv d.sectionEquiv
  have hu : J.StepInduced X U := hY.steps
  have hv : SectionAction hd V := hZ.direct hd
  have hf : U.Equivariant V e.direct.toAlgHom := by
    apply AlgebraAction.equivariant_action.mpr
    intro u z
    apply d.sectionEquiv.injective
    change d.sectionEquiv (V.rep.action u (e.direct z)) =
      d.sectionEquiv (e.direct (U.rep.action u z))
    rw [e.direct_apply,show d.sectionEquiv (V.rep.action u (e.direct z)) =
      Z.rep.action u (d.sectionEquiv (e.direct z)) from Z.alongEquiv_action _ _ _,e.direct_apply]
    rw [show J.stepSumEquiv (U.rep.action u z) = Y.rep.action u (J.stepSumEquiv z)
      from Y.alongEquiv_action _ _ _]
    exact he.on_rep u _
  exact ⟨U,V,hu,hv,hf,hf.testBoth.1,hf.testBoth.2,hu.quotients⟩

end HeightIso
end CharTwo.AffineGroup.Flag.Data
