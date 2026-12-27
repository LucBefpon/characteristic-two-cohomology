import PhaseTwo.NormalOrbitNecessity

/-! # All variants of the good intermediate-algebra test on a Galois chart -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B} {m : ℤ}
    [Field E] [Algebra K E] [CharP E 2]
open HeightField HeightKernel Isotypic

variable {L : Type} [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {σ : (splitTorus E F.rank).Hom (G.extendField E)}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
open GaloisLayer

open NormalField CharTwo.AffineGroup.AlgebraAction
variable {C : Type} [CommRing C] [Algebra K C] {Y : G.AlgebraAction C}

def SubalgebraGood (red : G.Reductive) (d : F.Data) (Y : G.AlgebraAction C)
    (i : B →ₐ[K] C) : Prop :=
  ∃ S : Subalgebra K C, i.range ≤ S ∧ ∃ Z : G.AlgebraAction S,
    Z.Equivariant Y S.val ∧ Nonempty (Filtered red Z d)

omit [CharP L 2] in
theorem subalgebra_test [IsDomain B] {Z : G.AlgebraAction (Norm B)}
    (hz : X.Equivariant Z (toNorm K B))
    (h : NormalOrbit.SubalgebraGood red d Z (toNorm K B)) : Intermediate red d X := by
  obtain ⟨S,hS,Y,hY,hg⟩ := h
  let k := (toNorm K B).codRestrict S fun b => hS ⟨b,rfl⟩
  refine ⟨S,inferInstance,inferInstance,Y,k,
    literal_intermediate S.val Subtype.val_injective (fun _ => rfl) ?_,hg⟩
  apply equivariant_action.mpr
  intro u b
  apply Subtype.ext
  exact (equivariant_action.mp hY u (k b)).symm.trans (equivariant_action.mp hz u b)

omit [CharP L 2] in
theorem intermediate_self [IsDomain B] (h : Nonempty (Filtered red X d)) :
    Intermediate red d X := by
  refine ⟨B,inferInstance,inferInstance,X,AlgHom.id K B,
    ⟨inferInstance,Function.injective_id,equivariant_action.mpr (fun _ _ => rfl),?_,?_⟩,h⟩
  · exact fun b => ⟨b,1,one_ne_zero,mul_one b⟩
  intro b
  let := (AlgHom.id K B).toAlgebra
  exact isIntegral_algebraMap (R := B) (x := b)

variable [FiniteDimensional K E] [IsGalois K E]
include hs

theorem top_good (d : F.Data) (i : B →ₐ[K] C) (h : GeometricSummand red E L Y) :
    NormalOrbit.SubalgebraGood red d Y i := by
  let S := (⊤ : Subalgebra K C)
  obtain ⟨Z,hZ⟩ := exists_of_injective Y S.val Subtype.val_injective
    (fun _ _ => ⟨⟨_,trivial⟩,rfl⟩)
  have he := rationalIso_of_equivariant (e := (Subalgebra.topEquiv : S ≃ₐ[K] C)) hZ
  exact ⟨S,le_top,Z,hZ,GeometricSummand.filtered hs d (TateForm.pull (scalar_iso E he) h)⟩

theorem tests (red : G.Reductive) (d : F.Data) {Z : G.AlgebraAction (Norm G.Cone)}
    (hz : (G.coneAction red.smooth).Equivariant Z (toNorm K G.Cone)) :
    List.TFAE [DerivedCover.Absolute red,
      Nonempty (Filtered red (G.coneAction red.smooth) d) ∨ Nonempty (Filtered red Z d),
      Intermediate red d (G.coneAction red.smooth),
      NormalOrbit.SubalgebraGood red d Z (toNorm K G.Cone),
      Nonempty (Filtered red Z d), GeometricallyGood Z] := by
  let := (SquarePair.domains red).1
  tfae_have 1 → 5 := cone_filtered hs red d hz
  tfae_have 5 → 2 := Or.inr
  tfae_have 2 → 3 := by
    rintro (h | h)
    · exact intermediate_self h
    exact ⟨_,inferInstance,inferInstance,Z,_,
      literal_intermediate (AlgHom.id K _) Function.injective_id (fun _ => rfl) hz,h⟩
  tfae_have 3 → 1 := necessary hs red d
  tfae_have 1 → 4 := fun ha => NormalOrbit.top_good hs d _ (cone_summand red hz ha)
  tfae_have 4 → 3 := NormalOrbit.subalgebra_test hz
  tfae_have 1 ↔ 6 := (simultaneous red hz).out 1 5
  tfae_finish

end PhaseTwo.NormalOrbit
