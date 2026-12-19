import CharTwo.VertexUpperScheme
import CharTwo.VertexBorelScheme
import CharTwo.VertexGoodFiltration
import CharTwo.VertexRationalHeight

/-!
# The test-algebra interpretation of the representation clauses in Theorem B

Both inverse twists have the weight-graded isomorphism for the smooth
positive unipotent subgroup scheme. The same filtrations and quotient
maps give filtrations of rational modules. The height comparison uses
rational algebra actions, including on the individual summands.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)
    (X : G.AlgebraAction B)

structure SchemeWeights : Prop where
  upper : Nonempty (d.SchemeUpperIso X)
  good : ∃ J : d.GoodFiltration X, J.Rational (G.separating_of_smooth red.smooth)
  height : ∃ (e : d.HeightIso X) (Y : G.AlgebraAction (d.GrW X)) (Z : G.AlgebraAction d.Cartan),
    (d.heightFiltration X).Induced X Y ∧ d.Translates Z ∧ Y.Equivariant Z e.equiv.toAlgHom ∧
    Representation.TestMap Y.rep Z.rep e.equiv.toLinearMap ∧
    (∀ m, ∃ V : G.Representation ((d.heightFiltration X).space m),
      Representation.TestMap V X.rep ((d.heightFiltration X).space m).subtype ∧
      Representation.TestMap V Y.rep ((d.heightFiltration X).term m)) ∧
    (∀ i : d.Λ,
      Representation.TestMap (Induced.rep (G.separating_of_smooth red.smooth) d.weights i.val)
        Z.rep (d.cartanFamily.incl i) ∧
      Representation.TestMap Z.rep
        (Induced.rep (G.separating_of_smooth red.smooth) d.weights i.val)
        (d.cartanFamily.component i))

/-- An equivalence, valid independently of the construction of the
good filtration or the height and upper comparison maps. -/
theorem schemeWeights_iff : d.SchemeWeights red X ↔ d.WeightConclusion X := by
  constructor
  · intro h
    obtain ⟨e,_⟩ := h.height
    obtain ⟨J,_⟩ := h.good
    exact ⟨(schemeUpper_iff red).mp h.upper,⟨e⟩,⟨J⟩⟩
  intro h
  obtain ⟨e⟩ := h.height
  obtain ⟨J⟩ := h.good
  exact ⟨(schemeUpper_iff red).mpr h.upper,
    ⟨J,J.rational (G.separating_of_smooth red.smooth)⟩,
    ⟨e,e.test (G.separating_of_smooth red.smooth)⟩⟩

theorem schemeWeights :
    d.SchemeWeights red (G.tateUntwist red.smooth) ∧
      d.SchemeWeights red (G.cupUntwist red.smooth) := by
  have h := CharTwo.theoremB K G red F d
  exact ⟨(d.schemeWeights_iff red _).mpr h.tate_weights,
    (d.schemeWeights_iff red _).mpr h.cohomology_weights⟩

end
end CharTwo.AffineGroup.Flag.Data
