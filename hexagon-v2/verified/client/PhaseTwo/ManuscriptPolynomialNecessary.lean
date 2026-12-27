import PhaseTwo.ManuscriptPolynomialCentral
import PhaseTwo.ManuscriptPolynomialVertex
import PhaseTwo.ManuscriptPolynomialFactors

/-!
# Polynomiality forces an actual torus times a product of copies of SL₂
-/
namespace PhaseTwo.ManuscriptPolynomial
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Rep
open CharTwo.Vertex CharTwo.AstraSprint.Levi CharTwo.Extension.FaceData
open PhaseTwo.ManuscriptOrbit.Smooth PhaseTwo.ManuscriptLate.Blocks
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G} {F : G.Flag} {d : F.Data} {r n : ℕ}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem necessary (red : G.Reductive) (h : PolynomialRing G) : IsProduct G := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨r,B,_,_,_,L,J,e,hs,hc,hi,⟨i⟩⟩ := even_decomposition red ((vertex_iff red d).mp h)
  obtain ⟨s,n,⟨u⟩⟩ := factors hs hc hi r
  exact ⟨s,n,⟨i.reverse.thenIso u⟩⟩

end
end PhaseTwo.ManuscriptPolynomial
