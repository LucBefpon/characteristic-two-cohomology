import PhaseTwo.OrbitFieldMarkedPairInduction

/-! Membership in arbitrary subgroups propagates across the canonical frame. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {L B : Type} [Field L] [CharP L 2] [IsAlgClosed L] [CommRing B] [Algebra L B] [Algebra.FiniteType L B] {H : AffineGroup L B} {P : H.Flag} {b : P.Data}

def contains (Z : Subgroup (H.Point L)) {a : P.P} (r : b.Root a) : Prop :=
  r.plus.u 1 ∈ Z ∧ r.minus.u 1 ∈ Z

omit [IsAlgClosed L] [Algebra.FiniteType L B] in
theorem representative {Z : Subgroup (H.Point L)} {a : P.P} {r : b.Root a}
    (h : contains Z r) : r.n ∈ Z := by
  rw [r.representative]
  exact Z.mul_mem (Z.mul_mem h.1 h.2) h.1

theorem frame_propagate {p : b.RootGroups} (fr : NCompatFrame p)
    (hb : b.RootSupport) (hd : b.NoDouble) (hr : b.RootRank)
    (Z : Subgroup (H.Point L))
    (hz : ∀ a (ha : a ∈ simpleRoots (posNegatedRoots b)),
      contains Z (fr.root a (mem_simpleRoots.mp ha).1)) :
    ∀ a (ha : a ∈ posNegatedRoots b), contains Z (fr.root a ha) := by
  have hn : p.n * p.n = 1 := by
    nth_rw 1 [← (hb.strong p).n_inv]
    exact inv_mul_cancel _
  refine propagate (reversed hb) hb hd (fun a ha => contains Z (fr.root a ha)) hz ?_
  intro a ha c hc hd' h1 h2
  obtain ⟨hp,hm,_⟩ := CharTwo.Extension.Rigidity.Root.n_compatible_conj_eq hb hd hr hn
    (mem_posNegatedRoots.mp ha).1 (mem_posNegatedRoots.mp hc).1
    (mem_posNegatedRoots.mp hd').1 (fr.compat a ha) (fr.compat c hc) (fr.compat _ hd')
  have hn' := representative h1
  unfold contains
  rw [← hp,← hm]
  exact ⟨Z.mul_mem (Z.mul_mem hn' h2.1) hn',Z.mul_mem (Z.mul_mem hn' h2.2) hn'⟩

end
end PhaseTwo.OrbitFieldMarkedPair
