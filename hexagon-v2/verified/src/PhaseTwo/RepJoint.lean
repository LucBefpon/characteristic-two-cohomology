import PhaseTwo.RepKernel
import PhaseTwo.OrbitOrder

/-!
# Simultaneous orbit maps

We use the joint algebra of `AstraSprint.TheoremD`. The construction
of its action and projections, adapted from its private lemmas, now
works with the individual orbit closures.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem joint_generated (a : joint X x Y y) :
    a ∈ Algebra.adjoin K (Set.range (jointLeft X x Y y) ∪ Set.range (jointRight X x Y y)) := by
  let S := Algebra.adjoin K (Set.range (jointLeft X x Y y) ∪ Set.range (jointRight X x Y y))
  have hle : joint X x Y y ≤ S.map (joint X x Y y).val := by
    apply Algebra.adjoin_le
    rintro _ (⟨b,rfl⟩ | ⟨c,rfl⟩)
    · exact ⟨jointLeft X x Y y b,Algebra.subset_adjoin (Or.inl ⟨b,rfl⟩),rfl⟩
    · exact ⟨jointRight X x Y y c,Algebra.subset_adjoin (Or.inr ⟨c,rfl⟩),rfl⟩
  obtain ⟨a',ha',he⟩ := hle a.property
  exact Subtype.ext he ▸ ha'

theorem equivariant_leg (s : G.Smooth)
    {J : Subalgebra K A} {Z : G.AlgebraAction J} (hZ : Z.Equivariant G.leftRegular J.val)
    {i : B →ₐ[K] J} (hi : ∀ b, (i b).val = X.orbitAt x b) : X.Equivariant Z i := by
  apply equivariant_iff.mpr
  apply (Representation.intertwines_points (G.separating_of_smooth s) X.rep Z.rep
    i.toLinearMap).mpr
  intro g b
  rw [act_rep,act_rep,AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply]
  apply Subtype.ext
  rw [← show G.leftRegular.act g (i b).val = (Z.act g (i b)).val from
    Equivariant.on_act hZ g (i b),hi,hi,X.orbitAt_act,← act_rep,G.leftRegular_points]

theorem joint_projections (s : G.Smooth) (X : G.AlgebraAction B) (x : B →ₐ[K] K)
    (Y : G.AlgebraAction C) (y : C →ₐ[K] K) :
    ∃ Z : G.AlgebraAction (joint X x Y y),
      Z.orbitAt (G.ε.comp (joint X x Y y).val) = (joint X x Y y).val ∧
      X.Equivariant Z (jointLeft X x Y y) ∧ Y.Equivariant Z (jointRight X x Y y) := by
  have sep := G.separating_of_smooth s
  let J := joint X x Y y
  have hs : Symbol.Weights.Stable G.leftRegular.rep.onPoints J.toSubmodule := by
    intro g a ha
    rw [act_rep]
    have hle : J ≤ J.comap (G.leftRegular.act g) := by
      apply Algebra.adjoin_le
      rintro _ (⟨b,rfl⟩ | ⟨c,rfl⟩)
      · change G.leftRegular.act g (X.orbitAt x b) ∈ J
        rw [← act_rep,G.leftRegular_points,← X.orbitAt_act]
        exact (jointLeft X x Y y (X.act g b)).property
      change G.leftRegular.act g (Y.orbitAt y c) ∈ J
      rw [← act_rep,G.leftRegular_points,← Y.orbitAt_act]
      exact (jointRight X x Y y (Y.act g c)).property
    exact hle ha
  have hex : ∃ Z : G.AlgebraAction J, Z.Equivariant G.leftRegular J.val := by
    apply exists_of_injective G.leftRegular _ Subtype.val_injective
    intro u a
    exact ⟨⟨_,Representation.stable_of_points sep _ _ hs a.property u⟩,rfl⟩
  obtain ⟨Z,hZ⟩ := hex
  refine ⟨Z,?_,equivariant_leg (x := x) s hZ (fun _ => rfl),
    equivariant_leg (x := y) s hZ (fun _ => rfl)⟩
  have he := hZ (1 : G.Point A).eval G.generic⁻¹
  rw [G.leftRegular_point,inv_inv,mul_one] at he
  exact he.symm


end PhaseTwo.Rep
