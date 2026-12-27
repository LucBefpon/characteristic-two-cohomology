import PhaseTwo.ManuscriptLateClassicalG2Source

/-! # Corollary 12.5 and Theorem 12.6, type G₂ -/
namespace PhaseTwo.ManuscriptLate.Classical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Residual PhaseTwo.Rep
open CharTwo.Vertex CharTwo.PhaseTwo.AC
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {L : AffineGroup K B} {ι : L.Hom G}
    {F : G.Flag} {J : L.Flag} {d : F.Data} {e : J.Data}
    {r : ℕ} {T : L.Torus r} {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
    [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
open CharTwo.DegreeTable CharTwo.AstraSprint CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees

theorem derived_diagram [Algebra.FiniteType K B] (red : G.Reductive) (redL : L.Reductive)
    (h : ι.ClosedImmersion) (hi : (ι.point (R := K)).range = _root_.commutator (G.Point K))
    {n : ℕ} {R : CartanSystem n} (ht : HasType d R) :
    ∃ (J : L.Flag) (e : J.Data), Nonempty (HasType e R) := by
  obtain ⟨_,_,_,p⟩ := placement red d h hi
  obtain ⟨J,e,u,q,hr⟩ := p.chamber red redL
  have hp (a) (b) (hb : b ∈ d.roots) : Lattice.pair a (d.coroot b) =
      Lattice.pair (u a) (e.coroot (u b)) := by
    have hbr : u b ∈ e.roots := hr ▸ Finset.mem_image_of_mem u hb
    rw [q.coroot red hb hbr,dual_pair]
  obtain ⟨g,hg⟩ := cartan_transport (d := d) (e := e) u hr (q.injective red)
    (q.reflects_sum red) hp
  exact ⟨J,e,⟨⟨ht.simpleEquiv.trans g,fun i j => (hg _ _).symm.trans (ht.cartan i j)⟩⟩⟩

theorem of_G2 (red : G.Reductive) (ht : HasType d typeG2) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone := by
  let S := _root_.commutator (G.Point K)
  have redH := derived_reductive red
  have hs := semisimple_of_perfect redH (hull_perfect red)
  let i := Hull.incl S
  obtain ⟨_,_,⟨ht'⟩⟩ := derived_diagram red redH (ι := i) (Hull.onto S) (derived_range red) ht
  obtain ⟨h1,h2⟩ := semisimple_G2 hs ht'
  let u := AlgEquiv.ofBijective i.pullN (derived_cone red (ι := i) (Hull.onto S) (derived_range red))
  exact ⟨IsIntegrallyClosed.of_equiv u.symm.toRingEquiv,gorenstein_equiv u.toRingEquiv h2⟩

theorem corollary12_5_G2 (red : G.Reductive) (ht : HasType d typeG2) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone ∧ Function.Bijective (grAdicToCone red) ∧
    Highest.involutionInitialIdeal G red.smooth = G.polyD.equations.radical := by
  obtain ⟨hn,hg⟩ := of_G2 red ht
  exact ⟨hn,hg,⟨grAdicToCone_injective red hn,grAdicToCone_surjective red⟩,
    initial_eq_radical_of_normal red hn⟩

theorem nonreduced_G2 (red : G.Reductive) (ht : HasType d typeG2) :
    ¬ IsReduced (G.Q ⧸ G.polyD.equations) ∧ ¬ IsReduced (A ⧸ Inversion.equations G.σ) := by
  obtain ⟨hl,hg⟩ := Metric.other_nonreduced red (.G2 ht)
  exact ⟨hl,hg (of_G2 red ht).1⟩

end
end PhaseTwo.ManuscriptLate.Classical
