import PhaseTwo.RepDProduct

/-!
# Equivariance of an affine graph from pointwise identities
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


variable {D : Type} [CommRing D] [Algebra K D]
omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem product_graph (sep : G.separating) (f : B →ₐ[K] D) (p : C →ₐ[K] D)
    (hc : ∀ g : G.Point K, ∃ θ : D →ₐ[K] D, (∀ b, f (X.act g b) = θ (f b)) ∧
      ∀ c, p (Y.act g c) = θ (p c)) :
    let t := (productMap f p).rangeRestrict
    ∃ Z : G.AlgebraAction (productMap f p).range,
      X.Equivariant Z (t.comp includeLeft) ∧ Y.Equivariant Z (t.comp includeRight) := by
  obtain ⟨W,hl,hr⟩ := product_algebra_action X Y
  let q := productMap f p
  let t := q.rangeRestrict
  let S := LinearMap.ker t.toLinearMap
  have hs : Symbol.Weights.Stable W.rep.onPoints S := by
    intro g z hz
    obtain ⟨θ,hf,hp⟩ := hc g
    have he : q.comp (W.act g) = θ.comp q := by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext
        intro b
        change productMap f p (W.act g (includeLeft (S := K) b)) = θ (productMap f p (includeLeft (S := K) b))
        rw [Equivariant.on_act hl,product_left,product_left,hf]
      apply AlgHom.ext
      intro c
      change productMap f p (W.act g (includeRight c)) = θ (productMap f p (includeRight c))
      rw [Equivariant.on_act hr,product_right,product_right,hp]
    have hz' : q z = 0 := congrArg Subtype.val (show t z = 0 from hz)
    rw [act_rep]
    apply LinearMap.mem_ker.mpr
    exact Subtype.ext ((DFunLike.congr_fun he z).trans ((congrArg θ hz').trans (map_zero θ)))
  obtain ⟨Z,hZ⟩ := W.exists_of_surjective t q.rangeRestrict_surjective
    (fun u z hz => Representation.stable_of_points sep _ _ hs hz u)
  refine ⟨Z,equivariant_action.mpr ?_,equivariant_action.mpr ?_⟩
  · intro u b
    exact (Equivariant.on_rep hZ u _).trans (congrArg t (Equivariant.on_rep hl u b))
  intro u c
  exact (Equivariant.on_rep hZ u _).trans (congrArg t (Equivariant.on_rep hr u c))

theorem product_graph_generates (f : B →ₐ[K] D) (p : C →ₐ[K] D) :
    let t := (productMap f p).rangeRestrict
    ∀ z, z ∈ Algebra.adjoin K
      (Set.range (t.comp includeLeft) ∪ Set.range (t.comp includeRight)) := by
  intro t z
  obtain ⟨u,rfl⟩ := (productMap f p).rangeRestrict_surjective z
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  | tmul b c =>
    rw [show b ⊗ₜ[K] c = (includeLeft (S := K) b : B ⊗[K] C) * includeRight c from by
      rw [includeLeft_apply,includeRight_apply,tmul_mul_tmul,mul_one,one_mul],map_mul]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨b,rfl⟩))
      (Algebra.subset_adjoin (Or.inr ⟨c,rfl⟩))


end PhaseTwo.Rep
