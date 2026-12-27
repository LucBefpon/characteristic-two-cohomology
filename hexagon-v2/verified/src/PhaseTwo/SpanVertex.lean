import PhaseTwo.SpanLieImage
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! # The vertex tangent-space statement for paired orbit closures -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank


theorem closure_affine_span (red : G.Reductive) (x : Null G) :
    affineSpan K (closure x) = (Submodule.span K (closure x)).toAffineSubspace := by
  have hz := zero_closure red x
  have h : 0 ∈ affineSpan K (closure x) := subset_affineSpan _ _ hz
  have e := (AffineSubspace.direction_eq_self_iff_zero_mem.mpr h).symm
  rw [direction_affineSpan,vectorSpan_eq_span_vsub_set_right K hz] at e
  simpa only [vsub_eq_sub,sub_zero,Set.image_id'] using e

def Bound (red : G.Reductive) (x : Null G) : Prop :=
  groupTangent (expPoint red x).val ≤ orbitSpan x.val

structure Vertex (red : G.Reductive) (x : Null G) : Prop where
  lie_inj : Function.Injective (lieDifferential red x)
  group_inj : Function.Injective (groupDifferential red x)
  lie_range : LinearMap.range (lieDifferential red x) = Submodule.span K (closure x)
  group_range : LinearMap.range (groupDifferential red x) = Submodule.span K (closure x)
  affine : affineSpan K (closure x) = (Submodule.span K (closure x)).toAffineSubspace

theorem vertex_of_bound (red : G.Reductive) (x : Null G) (h : Bound red x) :
    Vertex red x :=
  ⟨lieDifferential_inj red x,groupDifferential_inj red x,lie_image red x,by
    rw [group_image,closure_span red]
    exact le_antisymm h (lower red x),closure_affine_span red x⟩

theorem vertex_of_roots (red : G.Reductive) (x : Null G) {p : d.RootGroups} (hp : p.RootSpaces)
    (h : RootVectors p (orbitSpan x.val)) : Vertex red x :=
  ⟨lieDifferential_inj red x,groupDifferential_inj red x,lie_image red x,
    if_all_roots red x hp h,closure_affine_span red x⟩

theorem Vertex.equiv (red : G.Reductive) (x : Null G) (h : Vertex red x) :
    Nonempty (tangentSpace (groupOne red x) ≃ₗ[K] tangentSpace (lieOrigin red x)) :=
  ⟨((LinearEquiv.ofInjective _ h.group_inj).trans
    (LinearEquiv.ofEq _ _ (h.group_range.trans h.lie_range.symm))).trans
      (LinearEquiv.ofInjective _ h.lie_inj).symm⟩

end
end PhaseTwo.Span
