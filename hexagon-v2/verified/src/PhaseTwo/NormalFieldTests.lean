import PhaseTwo.NormalFieldGeometric
import PhaseTwo.RepDStrict

/-! # All forms of D(5) via geometric good filtration -/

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

variable [IsAlgClosed L] {F : (G.extendField L).Flag} (d : F.Data)

theorem whole_subalgebra (i : B →ₐ[K] C) (h : GoodAt d Y) : GoodSubalgebraAt d Y i := by
  let S := (⊤ : Subalgebra K C)
  obtain ⟨Z,hZ⟩ := exists_of_injective Y S.val Subtype.val_injective
    (fun _ _ => ⟨⟨_,trivial⟩,rfl⟩)
  refine ⟨S,le_top,Z,hZ,?_⟩
  let e : (L ⊗[K] S) ≃ₐ[L] (L ⊗[K] C) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (Subalgebra.topEquiv : S ≃ₐ[K] C)
  have he : (HeightField.action L Z).Equivariant (HeightField.action L Y) e.toAlgHom :=
    scalar_equivariant (Scalar.Extends.original K L S) (Scalar.Extends.original K L C)
      (HeightField.action_scalar L Z) (HeightField.action_scalar L Y)
      (fun x => Algebra.TensorProduct.map_tmul (AlgHom.id L L) S.val (1 : L) x) hZ
  exact Rep.good_pull (rationalIso_of_equivariant (e := e) he) (Classical.choice h)

theorem identity [IsDomain B] (h : GoodAt d X) : GoodIntermediateAt d X := by
  refine ⟨B,inferInstance,inferInstance,X,AlgHom.id K B,
    ⟨inferInstance,Function.injective_id,equivariant_action.mpr (fun _ _ => rfl),?_,?_⟩,h⟩
  · exact fun b => ⟨b,1,one_ne_zero,mul_one b⟩
  intro b
  let := (AlgHom.id K B).toAlgebra
  exact isIntegral_algebraMap (R := B) (x := b)

variable [CharP L 2] [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

theorem tests {Z : G.AlgebraAction (Norm G.Cone)}
    (hz : (G.coneAction red.smooth).Equivariant Z (toNorm K G.Cone)) :
    List.TFAE [DerivedCover.Absolute red,
      GoodAt d (G.coneAction red.smooth) ∨ GoodAt d Z,
      GoodIntermediateAt d (G.coneAction red.smooth),
      GoodSubalgebraAt d Z (toNorm K G.Cone),
      GoodAt d Z,
      ∃ J : d.GoodFiltration (HeightField.action L Z), Rep.StrictToEnd J ∧
        J.Rational ((G.extendField L).separating_of_smooth (red.extendField L).smooth)] := by
  let := (SquarePair.domains red).1
  tfae_have 5 ↔ 1 := good_cone red d hz
  tfae_have 5 → 4 := whole_subalgebra d _
  tfae_have 4 → 3 := subalgebra_test hz d
  tfae_have 3 → 1 := absolute_of_intermediate red d
  tfae_have 5 → 2 := Or.inr
  tfae_have 2 → 3 := fun h => h.elim (identity d)
    (fun h' => subalgebra_test hz d (whole_subalgebra d _ h'))
  tfae_have 5 ↔ 6 := Rep.strict_good_iff _
  tfae_finish

end PhaseTwo.NormalField
