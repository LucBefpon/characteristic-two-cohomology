import PhaseTwo.ManuscriptPicardPaired
import PhaseTwo.DerivedCoverSimple
import PhaseTwo.RepOrder

/-!
# A based simply connected cover for Corollary 10.3
-/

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

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

variable {ρ : Y.Hom (Der G)}

theorem based (red : G.Reductive) {H : G.Flag} (d : H.Data) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra.FiniteType K A)
      (Y : AffineGroup K A) (ρ : Y.Hom (Der G)) (b : Based d ρ) (F : Y.Flag) (q : F.Data),
      SchemeCover ρ ∧ F.T.τ.range = b.T.τ.range ∧
      Full red ρ ∧ ∀ x : Null G, ∃ (n : Y.Point K) (w : F.P ≃ₗ[ℤ] F.P),
        F.Implements n w.toLinearMap ∧ n^2 = 1 ∧ OpenAt F n ∧
        IsConj (expPoint red x).val ((derIncl G).point (ρ.point n)) ∧ Paired red x ρ q w := by
  obtain ⟨A,_,_,ft,Y,ρ,hρ,⟨b⟩⟩ := exists_based red d
  let := Y.finite_lie
  obtain ⟨_,hr,_⟩ := b.T.regular_line_exists b.T.local_split
  obtain ⟨P,N,hP,hN,he,_⟩ := inherited_chamber hρ.reductive b.T b.maximal hr
  let F : Y.Flag := ⟨_,b.T,b.maximal,P,N,hP,hN,he⟩
  obtain ⟨q⟩ := F.data_exists hρ.reductive
  exact ⟨A,_,_,ft,Y,ρ,b,F,q,hρ,rfl,corollary red hρ q⟩

theorem all_pairs (red : G.Reductive) :
    ∃ (H : G.Flag) (d : H.Data) (A : Type) (_ : CommRing A)
      (_ : Algebra K A) (_ : Algebra.FiniteType K A)
      (Y : AffineGroup K A) (ρ : Y.Hom (Der G)) (b : Based d ρ) (F : Y.Flag) (q : F.Data),
      SchemeCover ρ ∧ F.T.τ.range = b.T.τ.range ∧
      Full red ρ ∧ ∀ x : Null G, ∃ (n : Y.Point K) (w : F.P ≃ₗ[ℤ] F.P),
        F.Implements n w.toLinearMap ∧ n^2 = 1 ∧ OpenAt F n ∧
        IsConj (expPoint red x).val ((derIncl G).point (ρ.point n)) ∧ Paired red x ρ q w := by
  obtain ⟨H⟩ := flag_existence K G red
  obtain ⟨d⟩ := H.data_exists red
  exact ⟨H,d,based red d⟩

end PhaseTwo.ManuscriptPicard
