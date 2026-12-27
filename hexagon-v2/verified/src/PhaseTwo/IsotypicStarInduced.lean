import PhaseTwo.IsotypicStarCross

/-! # Geometric maps between costandard blocks over two splitting fields -/
namespace PhaseTwo.IsotypicStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open GroundSection
variable {E D L A B : Type} [Field E] [Field D] [Field L] [Algebra E L] [Algebra D L]
    [CharP E 2] [CharP D 2] [CharP L 2] [IsAlgClosed L]
    [CommRing A] [Algebra E A] [Algebra.FiniteType E A]
    [CommRing B] [Algebra D B] [Algebra.FiniteType D B]
    {Y : AffineGroup E A} {Z : AffineGroup D B}
    {F : (Y.extendField L).Flag} {F' : (Z.extendField L).Flag} {d : F.Data} {d' : F'.Data}
    {a : F.P} {b : F'.P}
    {ρ : (splitTorus E F.rank).Hom Y.frobeniusTwist}
    {ρ' : (splitTorus D F'.rank).Hom Z.frobeniusTwist}
    {U : Y.frobeniusTwist.Representation (induced d a)}
    {W : Z.frobeniusTwist.Representation (induced d' b)}

theorem induced_cross_zero (r : Y.Reductive) (r' : Z.Reductive)
    (hs : UpperField.Matches F ρ) (hs' : UpperField.Matches F' ρ')
    (hU : U.TestMap Y.frobeniusTwist.leftRegular.rep (induced d a).subtype)
    (hW : W.TestMap Z.frobeniusTwist.leftRegular.rep (induced d' b).subtype)
    (i : (Y.extendField L).Isomorphism (Z.extendField L))
    (hh : d.height a ≤ d'.height b) (hn : i.pullWeights (r'.extendField L) F F' b ≠ a)
    (T : (L ⊗[E] induced d a) →ₗ[L] L ⊗[D] induced d' b)
    (he : ∀ g x, T (test U L g x) = test W L (i.hom.point g) (T x)) :
    T = 0 := by
  obtain ⟨p⟩ := InducedHom.exists_form r hs d hU
  obtain ⟨q⟩ := InducedHom.exists_form r' hs' d' hW
  obtain ⟨z,hz⟩ := root_structure L _ (r.extendField L) F d
  let S : d.nabla a →ₗ[L] d'.nabla b :=
    { toFun x := q.e.symm (T (p.e x))
      map_add' x y := by rw [map_add,map_add,map_add]
      map_smul' c x := by rw [p.smul,map_smul,q.smul_symm]; rfl }
  have hp (g x) : p.e (inducedAct d.weights a g x) = test U L g (p.e x) := by
    rw [← Induced.onPoints ((Y.extendField L).separating_of_smooth (r.extendField L).smooth),
      p.act,test_apply,Hom.scalarExtension_point]
  have hq (g x) : q.e (inducedAct d'.weights b g x) = test W L g (q.e x) := by
    rw [← Induced.onPoints ((Z.extendField L).separating_of_smooth (r'.extendField L).smooth),
      q.act,test_apply,Hom.scalarExtension_point]
  have hs0 : S = 0 := by
    apply cross_zero (z.sectionData hz (r.extendField L)) (r'.extendField L) i hh hn
    intro g x
    apply q.e.injective
    rw [hq]
    change q.e (q.e.symm (T (p.e (inducedAct d.weights a g x)))) =
      test W L _ (q.e (q.e.symm (T (p.e x))))
    rw [q.e.apply_symm_apply,q.e.apply_symm_apply,hp,he]
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := p.e.surjective x
  apply q.e.symm.injective
  change S x = q.e.symm 0
  rw [hs0,map_zero]
  rfl

end
end PhaseTwo.IsotypicStar
