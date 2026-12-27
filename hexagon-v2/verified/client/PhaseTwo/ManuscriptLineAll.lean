import PhaseTwo.ManuscriptLinePaired
import PhaseTwo.ManuscriptSpringerAll

/-! # Both parts of Corollary 10.3 in terms of tensor-invertible modules -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

open _root_.PhaseTwo.Derived _root_.PhaseTwo.Normalize
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.AstraSprint.TheoremD CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Manuscript.Descent

open Lines
open scoped PhaseTwo.ManuscriptPicard.Unipotent

theorem corollary10_3_orbits [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K C]
     (red : G.Reductive) :
    ∃ (H : G.Flag) (d : H.Data) (A : Type) (_ : CommRing A)
      (_ : Algebra K A) (_ : Algebra.FiniteType K A)
      (Y : AffineGroup K A) (ρ : Y.Hom (Der G)) (b : Based d ρ) (F : Y.Flag) (q : F.Data),
      SchemeCover ρ ∧ F.T.τ.range = b.T.τ.range ∧
      PicFull red ρ ∧ ∀ x : Null G, ∃ (n : Y.Point K) (w : F.P ≃ₗ[ℤ] F.P),
        F.Implements n w.toLinearMap ∧ n^2 = 1 ∧ OpenAt F n ∧
        IsConj (expPoint red x).val ((derIncl G).point (ρ.point n)) ∧ PicPaired red x ρ q w := by
  obtain ⟨H,d,A,_,_,_,Y,ρ,b,F,q,hρ,he,hf,h⟩ := all_pairs red
  refine ⟨H,d,A,inferInstance,inferInstance,inferInstance,Y,ρ,b,F,q,hρ,he,hf.pic,fun x => ?_⟩
  obtain ⟨n,w,hn,hi,ho,hc,hp⟩ := h x
  exact ⟨n,w,hn,hi,ho,hc,hp.pic⟩

theorem corollary10_3_unipotent [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {p : ℕ} [Fact p.Prime] [CharP K p] (h : ManuscriptSpringer.DerivedIsogeny p π) :
    ∃ (_ : IsDomain (Unipotent.Coord p G)), Nonempty (Pic (Unipotent.Coord p G) ≃*
        (Unipotent.connected π h.finite).scheme.NaturalCharacter) := by
  obtain ⟨_,⟨e⟩⟩ := ManuscriptSpringer.corollary10_3 h
  exact ⟨inferInstance,⟨(picClass _).trans e⟩⟩

end PhaseTwo.ManuscriptPicard
