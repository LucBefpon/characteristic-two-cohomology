import CharTwo.VertexDenseCharacter
import CharTwo.SmoothDomain

/-!
# Abstract characters of points of the adjoint group

Everything needed for the canonical line is reduced to the same big
cell and root parametrizations used in the two-sided filtration.
A common point argument handles the passage from density to all points.
-/

noncomputable section
namespace CharTwo.AffineGroup

open Vertex Vertex.Family Canonical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem BigCell.trivial_of_torus [IsDomain A] (B : BigCell d.weights) (χ : G.Point K →* K)
    (ht : ∀ t ∈ F.T.τ.range, χ t = 1) (g : G.Point K) : χ g = 1 := by
  let I := (↥F.U) × (↥F.T.τ.range) × (↥F.U)
  let x : I → G.Point K := fun i => i.1.val⁻¹
  let y : I → G.Point K := fun i => i.2.1.val⁻¹
  let z : I → G.Point K := fun i => i.2.2.val
  refine dense_triples x y z B.n χ F.T.closed ht ?_ ?_ ?_ ?_ ?_ g
  · intro a ha
    apply B.dense
    intro u hu t htor v hv
    exact ha (⟨u,hu⟩,⟨t,htor⟩,⟨v,hv⟩)
  · exact fun i => (unipotents_inv i.1.property).2
  · exact fun i => F.T.τ.range.inv_mem i.2.1.property
  · exact fun i => i.2.2.property.2
  exact unipotent_character χ ⟨1,by rw [pow_one,pow_two,B.square_one]⟩

theorem Flag.Data.RootGroups.trivial_character (r : d.RootGroups) (B : BigCell d.weights)
    (h : G.Reductive) (χ : G.Point K →* K)
    (hz : ∀ g : G.Point K, (∀ a, g*a = a*g) → χ g = 1) (g : G.Point K) : χ g = 1 := by
  let := h.domain
  exact B.trivial_of_torus χ (fun _ ht => r.torus_trivial χ B hz ht) g

theorem Flag.Data.RootGroups.canonical_invariant (r : d.RootGroups) (B : BigCell d.weights)
    (h : G.Reductive) {D : ℕ} {p : ℤ} {w : Omega G.cupGrading D p} (hw : Generates w)
    (g : G.Point K) : G.cupAction_graded.omegaAction D p g w = w := by
  by_cases hn : w = 0
  · rw [hn,map_zero]
  obtain ⟨χ,hχ,hz⟩ := hw.character hn G.cup_zero_scalar G.cupAction_graded
  rw [hχ,r.trivial_character B h χ (fun _ hg => hz _ (cup_central B hg)),one_smul]

end CharTwo.AffineGroup
