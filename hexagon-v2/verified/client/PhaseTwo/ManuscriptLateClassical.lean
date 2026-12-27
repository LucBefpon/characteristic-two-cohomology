import PhaseTwo.ManuscriptLateDerivedCartan
import PhaseTwo.ManuscriptLateDerivedCone
import PhaseTwo.ManuscriptLateTypes
import AstraSprint.NormalCone

/-! # Corollary 12.5 and the necessary condition of Theorem 12.6 in A and C

Allow arbitrary central tori, mixed products and inseparable central
quotients. The commutator subgroup has the same reduced nullcone.
-/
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
open CharTwo.AstraSprint CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees

theorem of_type (red : G.Reductive) (hd : TypeAC d) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone := by
  let S := _root_.commutator (G.Point K)
  let H := Hull.scheme S
  have redH := derived_reductive red
  have hs := semisimple_of_perfect redH (hull_perfect red)
  let i := Hull.incl S
  have ht := derived_type red redH (ι := i) (Hull.onto S) (derived_range red) hd
  obtain ⟨J⟩ := flag_existence K H redH
  obtain ⟨e⟩ := J.data_exists redH
  obtain ⟨h1,h2⟩ := semisimple hs (ht J e)
  let u := AlgEquiv.ofBijective i.pullN (derived_cone red (ι := i) (Hull.onto S) (derived_range red))
  exact ⟨IsIntegrallyClosed.of_equiv u.symm.toRingEquiv,gorenstein_equiv u.toRingEquiv h2⟩

theorem corollary12_5_AC (red : G.Reductive) (hd : TypeAC d) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone ∧ Function.Bijective (grAdicToCone red) ∧
    Highest.involutionInitialIdeal G red.smooth = G.polyD.equations.radical := by
  obtain ⟨hn,hg⟩ := of_type red hd
  exact ⟨hn,hg,⟨grAdicToCone_injective red hn,grAdicToCone_surjective red⟩,
    initial_eq_radical_of_normal red hn⟩

theorem necessary_AC (red : G.Reductive) (hd : TypeAC d)
    (h : IsReduced (G.Q ⧸ G.polyD.equations) ∨ IsReduced (A ⧸ Inversion.equations G.σ)) :
    DerivedCover.Semisimple G ∧ DerivedCover.SimplyConnected G ∧ SymplecticBlocks.AllC d :=
  Metric.necessary red d (h.imp_right fun hg => ⟨(of_type red hd).1,hg⟩)

end
end PhaseTwo.ManuscriptLate.Classical
