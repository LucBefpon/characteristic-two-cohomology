import PhaseTwo.RepDGood

/-!
# The intermediate test on literal subalgebras of a normalization

The subalgebra needs only to contain the given ring. Its action is
required to match the ambient one on ground points. The proof recovers
scheme equivariance by separation, integrality from the square property
and birationality by clearing the same denominator in the normalization.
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
open _root_.PhaseTwo.DefectGood

def GoodSubalgebra (d : F.Data) (Y : G.AlgebraAction C) (j : B →ₐ[K] C) : Prop :=
  ∃ S : Subalgebra K C, j.range ≤ S ∧ ∃ U : G.AlgebraAction S,
    (∀ (g : G.Point K) (x : S), (U.act g x).val = Y.act g x.val) ∧
      Nonempty (d.GoodFiltration U)

variable {j : B →ₐ[K] C}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem equivariant_ground (sep : G.separating)
    (he : ∀ g b, Y.act g (j b) = j (X.act g b)) : X.Equivariant Y j := by
  apply equivariant_iff.mpr
  intro b
  apply sep.specialize_ext
  intro g
  refine (he g b).trans ?_
  change j (specialize B g (X.ρ b)) =
    specialize C g (Algebra.TensorProduct.map j (AlgHom.id K A) (X.ρ b))
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => rw [map_add,map_add,ht,hr,map_add,map_add]
  | tmul x a =>
    rw [specialize_simple,map_smul,Algebra.TensorProduct.map_tmul,specialize_simple]
    rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem subalgebra_intermediate (sep : G.separating) (n : Normalizes X Y j)
    {S : Subalgebra K C} (hs : j.range ≤ S) {U : G.AlgebraAction S}
    (hU : ∀ (g : G.Point K) (x : S), (U.act g x).val = Y.act g x.val) :
    Intermediate X U (j.codRestrict S fun b => hs ⟨b,rfl⟩) := by
  let := n.target
  let i := j.codRestrict S fun b => hs ⟨b,rfl⟩
  refine ⟨inferInstance,fun _ _ h => n.injective (congrArg Subtype.val h),?_,?_,?_⟩
  · apply equivariant_ground sep
    intro g b
    apply Subtype.ext
    rw [hU]
    exact Equivariant.on_act n.equivariant g b
  · intro x
    obtain ⟨a,b,hb,he⟩ := n.birational x.val
    exact ⟨a,b,hb,Subtype.ext he⟩
  intro x
  let := i.toAlgebra
  obtain ⟨a,ha⟩ := n.squares x.val
  apply IsIntegral.of_pow (show 0 < 2 by decide)
  have he : i a = x^2 := Subtype.ext ha
  rw [← he]
  exact isIntegral_algebraMap (R := B) (x := a)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem intermediate_subalgebra (n : Normalizes X Y j) (h : GoodIntermediate d X) :
    GoodSubalgebra d Y j := by
  obtain ⟨D,_,_,Z,i,hi,⟨J⟩⟩ := h
  obtain ⟨f,hf,he,ha⟩ := intermediate_embedding hi n
  let e := AlgEquiv.ofInjective f hf
  obtain ⟨U,hU⟩ := Z.exists_of_surjective e.toAlgHom e.surjective (by
    intro v c hc
    have hz := e.injective (hc.trans (map_zero _).symm)
    rw [hz,map_zero,map_zero])
  have h₁ := rationalIso_of_equivariant (e := e) hU
  refine ⟨f.range,?_,U,?_,good_pull h₁.symm J⟩
  · rintro _ ⟨b,rfl⟩
    exact ⟨i b,he b⟩
  intro g x
  obtain ⟨c,rfl⟩ := e.surjective x
  rw [h₁.act]
  exact ha g c

theorem good_subalgebra_iff (red : G.Reductive) (d : F.Data) (n : Normalizes X Y j) :
    GoodSubalgebra d Y j ↔ GoodIntermediate d X := by
  refine ⟨?_,intermediate_subalgebra n⟩
  rintro ⟨S,hs,U,hU,hf⟩
  exact ⟨S,inferInstance,inferInstance,U,_,
    subalgebra_intermediate (G.separating_of_smooth red.smooth) n hs hU,hf⟩

end PhaseTwo.Rep
