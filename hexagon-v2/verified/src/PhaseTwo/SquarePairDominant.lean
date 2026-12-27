import PhaseTwo.SquarePairInjective
import PhaseTwo.FieldTestDominant
import PhaseTwo.DExtension

/-! # Both directions of the dominant rational map criterion over arbitrary fields -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.AffineGroup.AlgebraAction
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem dominant_base (hd : HasDominantEquivariantRationalMapSymm red) :
    HasDominantEquivariantRationalMapSymm (red.extendField L) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  have hN : FieldTest.Compatible (G.scalarCone_extends L red.smooth)
      (G.coneAction red.smooth) ((G.extendField L).coneAction (red.extendField L).smooth) :=
    fun _ _ _ _ _ => G.scalarCone_point L red.smooth
  have hI : FieldTest.Compatible (G.scalarI_extends L)
      (G.involutionAction red.smooth) ((G.extendField L).involutionAction (red.extendField L).smooth) :=
    G.scalarI_point L red.smooth
  exact hd.imp (FieldTest.dominant _ _ hI hN) (FieldTest.dominant _ _ hN hI)

theorem absolute_of_dominant (hd : HasDominantEquivariantRationalMapSymm red) :
    DerivedCover.Absolute red :=
  (absolute_closed_iff (AlgebraicClosure K) red).mp
    (((theoremD (red.extendField (AlgebraicClosure K))).out 1 4).mp
      (dominant_base red (AlgebraicClosure K) hd))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem dominant_regular {B C : Type} [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Nontrivial C]
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {f : B →ₐ[K] C}
    (hi : Function.Injective f) (he : X.Equivariant Y f) :
    DominantEquivariantRationalMap X Y := by
  let u := IsScalarTower.toAlgHom K C (Localization.Away (1 : C))
  have hu : Function.Injective u := by
    intro x y e
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (1 : C) e
    simpa only [one_pow,one_mul] using hn
  refine ⟨1,one_ne_zero,u.comp f,hu.comp hi,?_⟩
  intro R _ _ p hp g hgp
  have lift (q : C →ₐ[K] R) (hq : IsUnit (q 1)) :
      (awayLiftAlgHom q hq).comp (u.comp f) = q.comp f :=
    AlgHom.ext fun b => awayLiftAlgHom_algebraMap q hq (f b)
  rw [lift,lift,he]

theorem both_of_absolute (h : DerivedCover.Absolute red) :
    DominantEquivariantRationalMap (G.involutionAction red.smooth) (G.coneAction red.smooth) ∧
    DominantEquivariantRationalMap (G.coneAction red.smooth) (G.involutionAction red.smooth) := by
  obtain ⟨dc,di⟩ := domains red
  obtain ⟨e,he,_⟩ := ((theoremD_scheme_field red).out 1 5).mp h
  exact ⟨dominant_regular e.injective he.1.forward,dominant_regular e.symm.injective he.1.backward⟩

theorem dominant_iff : HasDominantEquivariantRationalMapSymm red ↔ DerivedCover.Absolute red :=
  ⟨absolute_of_dominant red,fun h => Or.inl (both_of_absolute red h).1⟩

theorem dominant_forward_iff :
    DominantEquivariantRationalMap (G.involutionAction red.smooth) (G.coneAction red.smooth) ↔
    DerivedCover.Absolute red :=
  ⟨fun h => absolute_of_dominant red (Or.inl h),fun h => (both_of_absolute red h).1⟩

theorem dominant_backward_iff :
    DominantEquivariantRationalMap (G.coneAction red.smooth) (G.involutionAction red.smooth) ↔
    DerivedCover.Absolute red :=
  ⟨fun h => absolute_of_dominant red (Or.inr h),fun h => (both_of_absolute red h).2⟩

end
end PhaseTwo.SquarePair
