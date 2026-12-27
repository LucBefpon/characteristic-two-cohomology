import PhaseTwo.OrbitFieldMarkedPairScale

/-! The quadratic correction lives in the very same frame as the linear cascade. -/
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
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] (red : G.Reductive) {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
variable {B : Type} [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    {H : AffineGroup L B} {P : H.Flag} {d : F.Data} {b : P.Data}
    {e : P.P ≃ₗ[ℤ] F.P} {ι : H.Hom (G.extendField L)}

omit [Algebra.FiniteType L B] [CharP L 2] in
theorem reversed_correction (hex : b.Expansion) (hp : b.PositiveHeights)
    {a : P.P} (ha : a ∈ weightNeg4 b) : -a ∈ posNegatedRoots b := by
  refine mem_posNegatedRoots.mpr ⟨weightNeg4_neg_mem_roots b hex hp ha,?_⟩
  rw [map_neg,((mem_weightNeg4 b).mp ha).2.1]

include red hs

theorem moved_corrected (h : Matches ι e) (hc : ι.ClosedImmersion) {p : b.RootGroups}
    (fr : NCompatFrame p) (hb : p.RootSpaces) (hd : b.NoDouble) (hr : b.RootRank)
    (hex : b.Expansion) (hp : b.PositiveHeights) (hw : b.InvolutiveLongest)
    {t : TorusPoints L P.rank}
    (ht : ∀ a (ha : a ∈ posNegatedRoots b), contains (moved ι (P.T.τ t)) (fr.root a ha))
    (z : K) : correctedPoint hex hp (fr.toRootGroups hb hd hr) (algebraMap K L z)
      ∈ moved ι (P.T.τ t) := by
  rw [correctedPoint,fr.toRootGroups_lowerProduct hb hd hr hex hw]
  apply Subgroup.mul_mem
  · apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have hi := ht i.val (cascade_mem_posNegatedRoots hex hw i.property)
    rw [fr.cascade_eq] at hi
    exact (moved_root red hs h hc hb.support hd (b.recursion.subset i.property) hi).2 z
  · apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have hi := reversed_correction hex hp i.property
    have hi' := weightNeg4_neg_mem_roots b hex hp i.property
    have he : (fr.toRootGroups hb hd hr).root (-i.val) hi' = fr.root _ hi :=
      dite_eq_left hi
    rw [he,← map_pow]
    exact (moved_root red hs h hc hb.support hd hi' (ht _ hi)).2 (z^2)

end
end PhaseTwo.OrbitFieldMarkedPair
