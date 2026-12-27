import PhaseTwo.NormalFieldTests

/-! # Theorem D(5) over arbitrary characteristic-two fields -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.Geometric
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {K A B C : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)


/-- A single property on a rational action over K. Each choice of an algebraically
closed extension and geometric flag gets its own geometric filtration. -/
def GeometricallyGood [CommRing B] [Algebra K B] (X : G.AlgebraAction B) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (F : (G.extendField L).Flag) (d : F.Data), GoodAt d X

def IntermediateGood [CommRing B] [Algebra K B] (X : G.AlgebraAction B) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (Y : G.AlgebraAction R) (i : B →ₐ[K] R),
    Rep.Intermediate X Y i ∧ GeometricallyGood Y

def SubalgebraGood [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    (Z : G.AlgebraAction C) (i : B →ₐ[K] C) : Prop :=
  ∃ S : Subalgebra K C, i.range ≤ S ∧ ∃ Y : G.AlgebraAction S,
    Y.Equivariant Z S.val ∧ GeometricallyGood Y

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem top_good [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {Z : G.AlgebraAction C} (i : B →ₐ[K] C) (h : GeometricallyGood Z) : SubalgebraGood Z i := by
  let S := (⊤ : Subalgebra K C)
  obtain ⟨Y,hY⟩ := exists_of_injective Z S.val Subtype.val_injective
    (fun _ _ => ⟨⟨_,trivial⟩,rfl⟩)
  refine ⟨S,le_top,Y,hY,fun L _ _ _ F d => ?_⟩
  let e : (L ⊗[K] S) ≃ₐ[L] (L ⊗[K] C) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (Subalgebra.topEquiv : S ≃ₐ[K] C)
  have he : (HeightField.action L Y).Equivariant (HeightField.action L Z) e.toAlgHom :=
    scalar_equivariant (Scalar.Extends.original K L S) (Scalar.Extends.original K L C)
      (HeightField.action_scalar L Y) (HeightField.action_scalar L Z)
      (fun x => Algebra.TensorProduct.map_tmul (AlgHom.id L L) S.val (1 : L) x) hY
  exact Rep.good_pull (rationalIso_of_equivariant (e := e) he) (Classical.choice (h L F d))

theorem simultaneous {Y : G.AlgebraAction (Norm G.Cone)}
    (hy : (G.coneAction red.smooth).Equivariant Y (toNorm K G.Cone)) :
    List.TFAE [DerivedCover.Absolute red,
      GeometricallyGood (G.coneAction red.smooth) ∨ GeometricallyGood Y,
      IntermediateGood (G.coneAction red.smooth),
      SubalgebraGood Y (toNorm K G.Cone), GeometricallyGood Y] := by
  let M := AlgebraicClosure K
  obtain ⟨F⟩ := flag_existence M _ (red.extendField M)
  obtain ⟨d⟩ := F.data_exists (red.extendField M)
  have h := tests d red hy
  tfae_have 1 → 5 := by
    intro ha L _ _ _ F d
    let := charP_of_injective_algebraMap (algebraMap K L).injective 2
    exact (good_cone red d hy).mpr ha
  tfae_have 5 → 4 := top_good _
  tfae_have 4 → 1 := by
    rintro ⟨S,hs,V,hV,hg⟩
    exact (h.out 4 1).mp (show GoodSubalgebraAt d Y (toNorm K G.Cone) from ⟨S,hs,V,hV,hg M F d⟩)
  tfae_have 5 → 2 := Or.inr
  tfae_have 2 → 1 := fun he => (h.out 2 1).mp
    (he.imp (fun a => a M F d) (fun a => a M F d))
  tfae_have 3 → 1 := by
    rintro ⟨C,_,_,V,i,hi,hg⟩
    exact (h.out 3 1).mp (show GoodIntermediateAt d (G.coneAction red.smooth) from
      ⟨C,inferInstance,inferInstance,V,i,hi,hg M F d⟩)
  tfae_have 5 → 3 := by
    let := (SquarePair.domains red).1
    exact fun hg => ⟨_,inferInstance,inferInstance,Y,_,
      literal_intermediate (AlgHom.id K _) Function.injective_id (fun _ => rfl) hy,hg⟩
  tfae_finish

theorem theoremD_normal :
    ∃ (Y : G.AlgebraAction (Norm G.Cone)) (Z : G.AlgebraAction (Norm G.Involutions)),
      Lift (G.coneAction red.smooth) Y ∧ Lift (G.involutionAction red.smooth) Z ∧
      GeometricallyGood Z ∧
      List.TFAE [DerivedCover.Absolute red,
        GeometricallyGood (G.coneAction red.smooth) ∨ GeometricallyGood Y,
        IntermediateGood (G.coneAction red.smooth),
        SubalgebraGood Y (toNorm K G.Cone), GeometricallyGood Y] := by
  obtain ⟨⟨Y,hY⟩,⟨Z,hZ⟩⟩ := lifts red
  refine ⟨Y,Z,hY,hZ,?_,simultaneous red hY.model.equivariant⟩
  intro L _ _ _ F d
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  exact good_involution red d hZ.model.equivariant

end PhaseTwo.NormalField
