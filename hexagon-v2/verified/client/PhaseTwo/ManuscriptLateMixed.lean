import PhaseTwo.ManuscriptLateMixedSource

/-! # Corollary 12.5, normal Gorenstein scheme tangent cone in all types except E and F -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

open CharTwo.DegreeTable CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open Diagram
variable {F : G.Flag} {d : F.Data} {J : H.Flag} {e : J.Data}
    {n : ℕ} {T : CartanSystem n} {ι : H.Hom G} {P : Finset (Node d)}
attribute [local instance] tensor_finiteType
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Extension.Rigidity CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.Derived PhaseTwo.Residual
open CharTwo.AstraSprint CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees

theorem derived [Algebra.FiniteType K B] (red : G.Reductive) (redH : H.Reductive)
    (h : ι.ClosedImmersion) (hi : (ι.point (R := K)).range = _root_.commutator (G.Point K))
    (hd : NoEF d) : ∃ (J : H.Flag) (e : J.Data), NoEF e := by
  obtain ⟨_,_,_,p⟩ := Classical.placement red d h hi
  obtain ⟨J,e,u,q,hr⟩ := p.chamber red redH
  have hp (a) (b) (hb : b ∈ d.roots) : Lattice.pair a (d.coroot b) =
      Lattice.pair (u a) (e.coroot (u b)) := by
    have hbr : u b ∈ e.roots := hr ▸ Finset.mem_image_of_mem u hb
    rw [q.coroot red hb hbr,dual_pair]
  obtain ⟨g,hg⟩ := Classical.cartan_transport (d := d) (e := e) u hr (q.injective red)
    (q.reflects_sum red) hp
  exact ⟨J,e,transport g hg hd⟩

/-- Printed Corollary 12.5, with arbitrary central torus and isogeny type. -/
theorem corollary12_5 (red : G.Reductive) (hd : NoEF d) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone ∧ Function.Bijective (grAdicToCone red) ∧
    Highest.involutionInitialIdeal G red.smooth = G.polyD.equations.radical := by
  let S := _root_.commutator (G.Point K)
  have redH := derived_reductive red
  have hs := semisimple_of_perfect redH (hull_perfect red)
  let i := Hull.incl S
  obtain ⟨J,b,ht⟩ := derived red redH (ι := i) (Hull.onto S) (derived_range red) hd
  obtain ⟨h₁,h₂⟩ := semisimple hs ht
  let u := AlgEquiv.ofBijective i.pullN
    (Classical.derived_cone red (ι := i) (Hull.onto S) (derived_range red))
  have hn := IsIntegrallyClosed.of_equiv u.symm.toRingEquiv
  exact ⟨hn,Vertex.gorenstein_equiv u.toRingEquiv h₂,
    ⟨grAdicToCone_injective red hn,grAdicToCone_surjective red⟩,
    initial_eq_radical_of_normal red hn⟩

end
end PhaseTwo.ManuscriptLate.Mixed
