import CharTwo.DerivedCharacter

/-! # The simultaneous height and cohomological gradings on self-Ext -/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag}

namespace Flag.Data
variable (d : F.Data) (h : G.Reductive)

/-- Both gradings on the same algebra equivalence. The identification
with the direct sum is by multiplication of opposite-Borel sections. -/
def ExtGradedComparison : Prop :=
  ∃ (e : d.HeightIso (G.extUntwist h.smooth))
      (Y : G.AlgebraAction (d.GrW (G.extUntwist h.smooth))) (Z : G.AlgebraAction d.Cartan),
    (d.heightFiltration (G.extUntwist h.smooth)).Induced (G.extUntwist h.smooth) Y ∧
    d.Translates Z ∧ RationalIso Y Z e.equiv ∧ Representation.TestMap Y.rep Z.rep e.equiv.toLinearMap ∧
    ∀ (q : ℕ) (z : d.GrW (G.extUntwist h.smooth)),
      e.equiv z ∈ d.cartanPiece d.degree q ↔
      d.inducedPiece (G.extUntwist h.smooth) (Untwist.sub (G.FirstExtq q)) z

theorem ext_graded : d.ExtGradedComparison h := by
  obtain ⟨f,hf⟩ := (CharTwo.theoremB K G h F d).cohomological
  let a := G.untwistBar h.smooth
  let e := a.heightIso d f
  obtain ⟨Y,Z,hY,hZ,h₁,h₂,_⟩ := e.test (G.separating_of_smooth h.smooth)
  refine ⟨e,Y,Z,hY,hZ,rationalIso_of_equivariant h₁,h₂,fun q z => ?_⟩
  exact (hf q (a.heights d z)).trans (a.heights_piece d (G.extToCup_mem q) z)

end Flag.Data
end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.Flag.Data.ext_graded
#print axioms CharTwo.AffineGroup.Flag.Data.ext_weights
#print axioms CharTwo.AffineGroup.Flag.Data.ext_character
