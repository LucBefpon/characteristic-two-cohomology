import PhaseTwo.RepRational

/-!
# Products of affine rational actions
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
open scoped TensorProduct
open Algebra.TensorProduct


omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem act_restrict {T : Type} [CommRing T] [Algebra K T] (X : G.AlgebraAction B)
    (ρ : T →ₐ[K] T ⊗[K] A) (i : B →ₐ[K] T)
    (hi : ∀ b, ρ (i b) = Algebra.TensorProduct.map i (AlgHom.id K A) (X.ρ b))
    {R : Type} [CommRing R] [Algebra K R] (p : T →ₐ[K] R) (g : G.Point R) :
    (actValue ρ p g).comp i = X.point (p.comp i) g := by
  apply AlgHom.ext
  intro b
  change productMap p g.eval (ρ (i b)) = productMap (p.comp i) g.eval (X.ρ b)
  rw [hi]
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add,map_add,ht,hs,map_add]
  | tmul b a => rw [Algebra.TensorProduct.map_tmul,productMap_apply_tmul,productMap_apply_tmul]; rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem product_algebra_action (X : G.AlgebraAction B) (Y : G.AlgebraAction C) :
    ∃ Z : G.AlgebraAction (B ⊗[K] C), X.Equivariant Z includeLeft ∧ Y.Equivariant Z includeRight := by
  let i : B →ₐ[K] B ⊗[K] C := includeLeft
  let j : C →ₐ[K] B ⊗[K] C := includeRight
  let l := (Algebra.TensorProduct.map i (AlgHom.id K A)).comp X.ρ
  let r := (Algebra.TensorProduct.map j (AlgHom.id K A)).comp Y.ρ
  let ρ := productMap l r
  have hl (b : B) : ρ (i b) = Algebra.TensorProduct.map i (AlgHom.id K A) (X.ρ b) :=
    product_left l r b
  have hr (c : C) : ρ (j c) = Algebra.TensorProduct.map j (AlgHom.id K A) (Y.ρ c) :=
    product_right l r c
  have el := @act_restrict K A _ _ _ G B _ _ _ _ _ X ρ i hl
  have er := @act_restrict K A _ _ _ G C _ _ _ _ _ Y ρ j hr
  refine ⟨⟨ρ,?_,?_⟩,equivariant_iff.mpr hl,equivariant_iff.mpr hr⟩
  · intro R _ _ p
    apply Algebra.TensorProduct.ext
    · exact (el p 1).trans (X.point_one _)
    exact (er p 1).trans (Y.point_one _)
  intro R _ _ p g h
  apply Algebra.TensorProduct.ext
  · exact (el p (g*h)).trans ((X.point_mul _ g h).trans
      ((congrArg (fun q => X.point q h) (el p g).symm).trans (el _ h).symm))
  exact (er p (g*h)).trans ((Y.point_mul _ g h).trans
    ((congrArg (fun q => Y.point q h) (er p g).symm).trans (er _ h).symm))

end PhaseTwo.Rep
