import PhaseTwo.ManuscriptLateBlocksFactor
import PhaseTwo.ManuscriptLateProductLie
import PhaseTwo.ManuscriptLateEtaleLie

/-! # Theorem 12.6, reduction to the connected components of the diagram

These equivalences concern the original ideals on both sides. The proof
uses the affine isomorphism constructed from the two derived Levis.
-/
namespace PhaseTwo.ManuscriptLate.Blocks
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Rep
open CharTwo.Vertex CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 990000
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G} {F : G.Flag} {J : L.Flag} {d : F.Data} {e : J.Data}
    {i j : Node d}
attribute [local instance] tensor_finiteType
variable {S : Finset (Node d)} {P : M.Flag} {b : P.Data}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]

theorem reduced_iff (hs : Semisimple G) (hc : SimplyConnected G)
    (h : Factor d S ι e) (k : Factor d Sᶜ κ b)
    (ho : ∀ i ∈ S, ∀ j ∈ Sᶜ, cartan d j i = 0) :
    (IsReduced (G.Q ⧸ G.polyD.equations) ↔
      IsReduced (L.Q ⧸ L.polyD.equations) ∧ IsReduced (M.Q ⧸ M.polyD.equations)) ∧
    (IsReduced (A ⧸ Inversion.equations G.σ) ↔
      IsReduced (B ⧸ Inversion.equations L.σ) ∧ IsReduced (C ⧸ Inversion.equations M.σ)) := by
  obtain ⟨f,_⟩ := factorization hs hc h k ho
  have he := etale_of_iso f
  exact ⟨(EtalePower.lie_reduced_iff (π := f.hom) he).trans (Product.lie_reduced_iff L M),
    (EtalePower.group_reduced_iff (reductive h.semisimple.reductive k.semisimple.reductive)
      (isogeny_of_iso f) he).trans (Product.group_reduced_iff L M)⟩

theorem factor_reduced (hs : Semisimple G) (hc : SimplyConnected G)
    (h : Factor d S ι e) (ho : ∀ i ∈ S, ∀ j ∈ Sᶜ, cartan d j i = 0)
    (hr : IsReduced (A ⧸ Inversion.equations G.σ)) : IsReduced (B ⧸ Inversion.equations L.σ) := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨k⟩⟩ := exists_factor hs hc d Sᶜ
  exact ((reduced_iff hs hc h k ho).2.mp hr).1

end
end PhaseTwo.ManuscriptLate.Blocks
