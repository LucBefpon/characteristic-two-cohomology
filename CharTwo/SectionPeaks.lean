import CharTwo.SectionRoots

/-! # The height comparison on sections before passage through the vertex -/
namespace CharTwo.AffineGroup.Arc
open Symbol Vertex
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  (c : G.Arc K) (ht : c.tangent ≠ 0) (s : G.Smooth)

section
variable [IsReduced A]

theorem evSections_invariant (x : Puncture G.polyD) :
    c.evSections ht x ∈ G.rightInvariants ((G.coneAction s).stabilizer c.coneVelocity) := by
  intro g hg
  have he : (G.rightPull g).comp (c.evSections ht) = c.evSections ht := by
    apply SectionPull.unique
    intro a
    change G.rightPull g (c.evSections ht (Vertex.restrict G.polyD a)) = c.orbit.polyEv a
    rw [c.evSections_restrict,polyEv,AlgHom.comp_apply,← c.orbit_cone s]
    exact (G.coneAction s).orbitAt_invariant c.coneVelocity _ g hg
  exact DFunLike.congr_fun he x

theorem sectionRoot_invariant (x : Untwist K ↥(Puncture G.polyD)) :
    c.sectionRoot ht s x ∈ G.rightInvariants ((G.coneAction s).stabilizer c.coneVelocity) := by
  let := G.coordinate_char
  intro g hg
  apply frobenius_inj A 2
  change G.rightPull g (c.sectionRoot ht s x) ^ 2 = c.sectionRoot ht s x ^ 2
  rw [← map_pow,c.sectionRoot_sq]
  exact c.evSections_invariant ht s _ g hg

end

variable [IsDomain A] [IsReduced ↥(Puncture G.polyD)] {c ht s}
  {e : d.Expansion} {B : BigCell d.boundedWeights} {o : BigCell.Opposition e.doubled}
  (D : B.Ordinary o) (h : B.TestOrbit c) (s : G.Smooth)
  (X : G.AlgebraAction (Untwist K ↥(Puncture G.polyD)))
  (hx : ∀ g, X.act g = sectionPoints (G := G) g)

include hx in
omit [IsReduced ↥(Puncture G.polyD)] in
theorem sectionRoot_act (ht : c.tangent ≠ 0) (g : G.Point K) (x : Untwist K ↥(Puncture G.polyD)) :
    c.sectionRoot ht s (X.act g x) = G.regularL g (c.sectionRoot ht s x) := by
  rw [hx,c.sectionRoot_left]

include hx in
theorem sectionPeaks (a : d.OrbitData ((G.coneAction s).stabilizer c.coneVelocity)) :
    d.Peaks X (G.ε.comp (c.sectionRoot h.tangent s)) :=
  a.peaks X _ (c.sectionRoot_injective h.tangent s h.dense.dominant)
    (c.sectionRoot_invariant h.tangent s) (sectionRoot_act s X hx h.tangent)

include D hx in
theorem sections_full (p : d.Peaks X (G.ε.comp (c.sectionRoot h.tangent s))) : p.Full := by
  apply p.full_of_lower D.twoSided.finite_sections
  apply p.lower_of_layers D.twoSided.finite_sections
    (c.sectionRoot_injective h.tangent s h.dense.dominant) (sectionRoot_act s X hx h.tangent) B.split
  intro n
  refine ⟨c.target h.tangent B.split n,?_,D.target_size h s (square_roots K) n⟩
  intro x hx
  rw [c.sectionRoot_sq,Untwist.val_of]
  exact hx

end
end CharTwo.AffineGroup.Arc
