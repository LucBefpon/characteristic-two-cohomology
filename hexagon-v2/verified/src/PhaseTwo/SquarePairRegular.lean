import PhaseTwo.SquarePairObstruction

/-! # The geometric integration isomorphism as a relation on the ground algebras -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.PhaseTwo.AC
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable {e : G.Involutions ≃ₐ[K] G.Cone}

theorem identity_symm :
    Paired red (AlgHom.id K G.Cone) e.toAlgHom ↔
      Paired red e.symm.toAlgHom (AlgHom.id K G.Involutions) := by
  constructor
  · intro h a
    change e.symm (onCone red a) = onGroup red a
    exact e.symm_apply_eq.mpr (h a)
  intro h a
  change onCone red a = e (onGroup red a)
  exact e.symm_apply_eq.mp (h a)

theorem geometric_iff (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (f : G.Involutions →ₐ[K] G.Cone) :
    Paired red (AlgHom.id K G.Cone) f ↔
    ∀ x : Null (G.extendField L), ∀ b : G.Involutions,
      involutionEval (expPoint (red.extendField L) x).val
        (expPoint (red.extendField L) x).property (G.scalarI L b) =
      coneEval x.val x.property (G.scalarCone L red.smooth (f b)) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  constructor
  · intro h x b
    exact DFunLike.congr_fun ((paired_geometric red L x).right
      (h.map ((G.scalarCone_extends L red.smooth).point (coneEval x.val x.property)))) b
  intro h a
  apply (G.scalarCone_extends L red.smooth).injective
  apply cone_ext
  intro x
  exact ((paired_geometric red L x) a).trans (h x (onGroup red a))

theorem pair_iso (h : DerivedCover.Absolute red) :
    ∃! e : G.Involutions ≃ₐ[K] G.Cone, Paired red (AlgHom.id K G.Cone) e.toAlgHom := by
  obtain ⟨e,he,_⟩ := ((theoremD_scheme_field red).out 1 5).mp h
  have hp := (geometric_iff red (AlgebraicClosure K) e.toAlgHom).mpr he.2
  let := (domains red).1
  refine ⟨e,hp,?_⟩
  intro u hu
  exact AlgEquiv.ext fun b => DFunLike.congr_fun (Paired.right hu hp) b

theorem integration_iff (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] :
    Ground.GeometricIntegration red L e ↔ Paired red (AlgHom.id K G.Cone) e.toAlgHom := by
  constructor
  · exact fun h => (geometric_iff red L e.toAlgHom).mpr h.2
  intro h
  have ha : DerivedCover.Absolute red := ((theoremD_scheme_field red).out 2 1).mp
    (show CharTwo.ExtensionA204.ChowObstruction.AbstractVarietyIso K G from ⟨e⟩)
  obtain ⟨u,hu,_⟩ := Ground.unique_over_field red ((absolute_closed_iff L red).mpr ha)
  have hp := (geometric_iff red L u.toAlgHom).mpr hu.2
  let := (domains red).1
  have : e = u := AlgEquiv.ext fun b => DFunLike.congr_fun (h.right hp) b
  rwa [this]

end
end PhaseTwo.SquarePair
