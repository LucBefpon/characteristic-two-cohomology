import CharTwo.TorusWeights
import CharTwo.VertexCartan

/-!
# Theorems A and B for tori, including the canonical generator

The polynomial algebra in zero variables with basis {1} is a homogeneous
presentation of the actual cohomology ring. The general local duality
proof applies without a positive-dimensional puncture.
-/
namespace CharTwo
open Vertex
noncomputable section
set_option autoImplicit false

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [Nontrivial R]

theorem scalar_dimension (h : Function.Surjective (algebraMap K R)) :
    ringKrullDim R = 0 := by
  let e := RingEquiv.ofBijective (algebraMap K R) ⟨(algebraMap K R).injective,h⟩
  exact e.symm.ringKrullDim.trans (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance)

theorem scalar_presentation (h : Function.Surjective (algebraMap K R)) {H : ℤ → R → Prop}
    (hone : H 0 1) :
    Free.Presentation K H 1 (fun _ : Unit => 0) (fun _ : Empty => 0) (fun _ => 1) := by
  let : Unique (Free.Key Empty Unit) := ⟨⟨((),0)⟩,fun _ => Subsingleton.elim _ _⟩
  refine ⟨by decide,fun _ => by simp,fun i => i.elim,fun _ => hone,?_,?_⟩
  · exact linearIndependent_unique_iff.mpr ((Free.word_zero _ _ ()).trans_ne one_ne_zero)
  · apply top_unique
    intro x _
    obtain ⟨c,rfl⟩ := h x
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨((),0),Free.word_zero _ _ ()⟩)

namespace AffineGroup
variable {A : Type} [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

omit [IsAlgClosed K] in
theorem canonical_scalar [IsDomain G.H] (scalar : Function.Surjective (algebraMap K G.H)) :
    G.CanonicalShift 0 := by
  let P := scalar_presentation (H := Duality.Degree G.cupGrading) scalar G.cupGrading.one
  have hd := Duality.canonical (U := G.cupGrading) P G.internalGrading
    (b := ()) (τ := Equiv.refl _) (p := 0) (fun _ => rfl) (by simp)
  rw [Fintype.card_eq_zero] at hd
  obtain ⟨w,hw⟩ := hd
  exact ⟨w,hw,fun g => G.cupAction_graded.omega_trivial (G.cupAction.scalar_act scalar g) w⟩

namespace Flag.Toral
variable {F : G.Flag} (h : F.Toral) (d : F.Data) (s : G.Smooth)
include h

theorem theoremB : d.TheoremBAt s := by
  have sep := G.separating_of_smooth s
  have hc := F.T.cup_scalar h sep
  have ht := F.T.tate_scalar h sep
  let := (F.T.theoremA h s).cohomology_ring.domain
  let : Nontrivial G.T := G.tateCounit.toRingHom.domain_nontrivial
  let : Nontrivial (Untwist K G.H) := (Untwist.of K G.H).symm.toRingHom.domain_nontrivial
  let : Nontrivial (Untwist K G.T) := (Untwist.of K G.T).symm.toRingHom.domain_nontrivial
  have comparison := h.cohomological d s
  exact ⟨(scalar_dimension hc).trans (by simp [h.dimension]),
    (scalar_dimension ht).trans (by simp [h.dimension]),
    h.weights d _ (Untwist.scalar ht),h.weights d _ (Untwist.scalar hc),
    comparison, comparison.character (h.expansion d), by rw [h.dimension]; exact canonical_scalar hc⟩

theorem joint : G.TheoremAAt s ∧ d.TheoremBAt s :=
  ⟨F.T.theoremA h s,h.theoremB d s⟩

end Flag.Toral

theorem IsSplitTorus.theorems (h : G.IsSplitTorus) (red : G.Reductive) :
    G.TheoremAAt red.smooth ∧ Nonempty G.Flag ∧
    ∀ F : G.Flag, Nonempty F.Data ∧ ∀ d : F.Data, d.TheoremBAt red.smooth :=
  ⟨h.theoremA red.smooth,(h.choices red).1, fun F =>
    ⟨(h.choices red).2 F,fun d => (F.toral_of_split h).theoremB d red.smooth⟩⟩

theorem Flag.Data.RootRank.joint_empty {F : G.Flag} {d : F.Data} (rank : d.RootRank)
    (red : G.Reductive) (he : d.roots = ∅) :
    G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth :=
  (rank.toral red he).joint d red.smooth

end AffineGroup
end
end CharTwo
