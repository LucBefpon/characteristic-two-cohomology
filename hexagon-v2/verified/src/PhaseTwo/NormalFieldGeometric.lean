import PhaseTwo.NormalFieldNatural

/-! # Scalar comparison of the lifted actions and geometric good filtrations -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {X' : (G.extendField L).AlgebraAction U} {Y' : (G.extendField L).AlgebraAction W}

theorem lifted_iso [IsDomain B] [IsDomain U] [Algebra.IsIntegral K L]
    (sep : (G.extendField L).separating)
    (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x)) (h : Criterion X')
    {V : G.AlgebraAction (Norm B)} {Z : (G.extendField L).AlgebraAction (Norm U)}
    (hv : X.Equivariant V (toNorm K B)) (hz : X'.Equivariant Z (toNorm L U)) :
    RationalIso (HeightField.action L V) Z (comparison hb hx h).equiv :=
  CohomologyHeight.rational_base _ (coaction_lift hb _ sep hx hz toNorm_injective
    (normMap_apply hb) norm_fractions hv)

section
variable [CharP K 2] [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive) {F : (G.extendField L).Flag} (d : F.Data)

theorem good_cone {Y : G.AlgebraAction (Norm G.Cone)}
    (hy : (G.coneAction red.smooth).Equivariant Y (toNorm K G.Cone)) :
    GoodAt d Y ↔ DerivedCover.Absolute red := by
  let := (SquarePair.domains red).1
  let r := red.extendField L
  let := (SquarePair.domains r).1
  constructor
  · intro hg
    exact absolute_of_intermediate red d ⟨_,inferInstance,inferInstance,Y,_,
      literal_intermediate (AlgHom.id K _) Function.injective_id (fun _ => rfl) hy,hg⟩
  intro ha
  obtain ⟨Z,hZ,hT⟩ := Rep.cone_literal_tests r
  have ht := hT F d
  unfold Rep.LiteralTests at ht
  obtain ⟨J⟩ := (ht.out 3 4).mp ((geometric_criterion red d).mpr ha)
  exact Rep.good_pull (cone_natural red hy hZ.equivariant) J

theorem good_involution {Y : G.AlgebraAction (Norm G.Involutions)}
    (hy : (G.involutionAction red.smooth).Equivariant Y (toNorm K G.Involutions)) :
    GoodAt d Y := by
  let := (SquarePair.domains red).2
  let r := red.extendField L
  let := (SquarePair.domains r).2
  obtain ⟨Z,hZ,hT⟩ := geometric_involutions r
  exact Rep.good_pull (inv_natural red hy hZ.equivariant) (Classical.choice (hT F d))

end

end PhaseTwo.NormalField
