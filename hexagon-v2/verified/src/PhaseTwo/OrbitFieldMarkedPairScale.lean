import PhaseTwo.OrbitFieldMarkedPairNormalize

/-! Rationality of the tangent and all ground values from a marked parameter. -/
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

include red hs

omit [Algebra.FiniteType L B] in
theorem moved_parameter (h : Matches ι e) (hc : ι.ClosedImmersion)
    {a : P.P} (ha : a ≠ 0) (q : P.Parameter a) (hq : q.vector ≠ 0)
    {t : TorusPoints L P.rank} (ht : q.u 1 ∈ moved ι (P.T.τ t)) :
    localAd (P.T.τ t) q.vector ∈ vectors ι ∧
    ∀ z : K, q.u (algebraMap K L z) ∈ moved ι (P.T.τ t) := by
  rw [mem_moved,q.scales,mul_one] at ht
  refine ⟨?_,fun z => ?_⟩
  · rw [q.vector_weight t]
    exact (parameter red hs h hc ha q hq _).mp ht
  · rw [mem_moved,q.scales]
    exact parameter_multiple red hs h hc ha q hq ht z

omit [Algebra.FiniteType L B] in
theorem moved_root (h : Matches ι e) (hc : ι.ClosedImmersion)
    (hb : b.RootSupport) (hd : b.NoDouble)
    {a : P.P} (ha : a ∈ b.roots) {r : b.Root a}
    {t : TorusPoints L P.rank} (ht : contains (moved ι (P.T.τ t)) r) :
    localAd (P.T.τ t) r.minus.vector ∈ vectors ι ∧
    ∀ z : K, r.minus.u (algebraMap K L z) ∈ moved ι (P.T.τ t) :=
  moved_parameter red hs h hc (neg_ne_zero.mpr ((b.positive a).mp ha).1)
    r.minus (r.minus_vector hb hd ha) ht.2

omit [Algebra.FiniteType L B] in
theorem moved_cascade (h : Matches ι e) (hc : ι.ClosedImmersion) {p : b.RootGroups}
    (fr : NCompatFrame p) (hb : b.RootSupport) (hd : b.NoDouble)
    (hex : b.Expansion) (hw : b.InvolutiveLongest)
    (r : b.CascadeParameters) (he : ∀ i, p.member i = r.root i)
    {t : TorusPoints L P.rank}
    (ht : ∀ a (ha : a ∈ posNegatedRoots b), contains (moved ι (P.T.τ t)) (fr.root a ha)) :
    localAd (P.T.τ t) r.X ∈ vectors ι := by
  rw [CascadeParameters.X,map_sum]
  refine (vectors ι).sum_mem fun i _ => ?_
  have hi := ht i.val (cascade_mem_posNegatedRoots hex hw i.property)
  rw [fr.cascade_eq,he] at hi
  exact (moved_root red hs h hc hb hd (b.recursion.subset i.property) hi).1

end
end PhaseTwo.OrbitFieldMarkedPair
