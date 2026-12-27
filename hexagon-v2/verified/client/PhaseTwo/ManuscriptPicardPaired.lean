import PhaseTwo.ManuscriptPicardClassificationForm
import PhaseTwo.ManuscriptPicardInvolutions
import PhaseTwo.ManuscriptPicardLie

/-!
# Picard groups of the paired normalizations

The class formula evaluates the canonical bundle on the subgroup scheme,
including its points over nonreduced algebras. The Weyl vector is given
by twice its value equalling the sum of the positive roots.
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

def Paired (red : G.Reductive) (x : Null G) (ρ : Y.Hom (Der G))
    (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  letI := (ManuscriptVolume.normal red x).target
  letI := (group_normalization red x).target
  Subsingleton (ClassGroup (ManuscriptVolume.S red x)) ∧
    ∃ (U : Y.SubgroupEquations) (ϕ : ClassGroup (orbit_normal red x) ≃* Characters U.scheme),
      (∀ (R : Type) [CommRing R] [Algebra K R], U.points R = minus ρ F w R) ∧
      ∃ (κ : F.P) (ι : Type) (_ : Fintype ι) (I : Grading.FractionUnits (orbit_normal red x)),
        (2 : ℤ) • κ = (∑ b ∈ d.roots, b) ∧
        ringKrullDim (orbit_normal red x) = ↑(Fintype.card ι) ∧
        Nonempty (I.val ≃ₗ[orbit_normal red x] canonical K ι (orbit_normal red x)) ∧
        (ϕ (Grading.classMap I)).val.val = U.incl.pull (F.T.charLift κ)

theorem paired (red : G.Reductive) (x : Null G) (hρ : SchemeCover ρ)
    (d : F.Data) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (ho : OpenAt F n) (he : IsConj (expPoint red x).val ((derIncl G).point (ρ.point n))) :
    Paired red x ρ d w := by
  let := (group_normalization red x).target
  let := orbit_normal_finite red x
  let rd := derived_reductive red
  let ry := hρ.reductive
  obtain ⟨y,hy⟩ := (expEquiv ry).surjective ⟨n,hi⟩
  have hy' : (expPoint ry y).val = n := congrArg Subtype.val hy
  obtain ⟨z,hz⟩ := (expEquiv rd).surjective ⟨ρ.point n,by rw [← map_pow,hi,map_one]⟩
  have hz' : (expPoint rd z).val = ρ.point n := congrArg Subtype.val hz
  obtain ⟨e⟩ := transport_K red x z (by rw [hz']; exact he)
  let m : Mark rd ry ρ z y F w :=
    ⟨hρ.isogeny,d,n,hn,hi,ho,by rw [hy'],by rw [hy',hz']⟩
  have hs := semisimple red hρ
  obtain ⟨ϕ,_,hd,hc⟩ := Label.classified m e hs hρ.simply
    (by rw [hy']; exact hn) (by rw [hy']; exact ho)
  obtain ⟨κ,hκ⟩ := ManuscriptGorenstein.half_sum hs hρ.simply d
  obtain ⟨I,hI,hϕ⟩ := hc κ hκ
  refine ⟨lie red x,m.equations,ϕ,fun _ _ _ => rfl,κ,Toral.Index m,inferInstance,I,
    hκ,hd,hI,?_⟩
  rw [hϕ]
  exact Label.restrict_val m κ

def Full (red : G.Reductive) (ρ : Y.Hom (Der G)) : Prop :=
  letI := (paired_domains red).2
  ∃ U : Y.SubgroupEquations,
    (∀ (R : Type) [CommRing R] [Algebra K R] (z : Y.Point R),
      z ∈ U.points R ↔ ρ.point z = 1 ∧ z^2 = 1) ∧
    Nonempty (ClassGroup G.Involutions ≃* Characters U.scheme)

/-- All characteristic-two conclusions in the first paragraph of Corollary 10.3. -/
theorem corollary (red : G.Reductive) (hρ : SchemeCover ρ) (d : F.Data) :
    Full red ρ ∧ ∀ x : Null G, ∃ (n : Y.Point K) (w : F.P ≃ₗ[ℤ] F.P),
      F.Implements n w.toLinearMap ∧ n^2 = 1 ∧ OpenAt F n ∧
      IsConj (expPoint red x).val ((derIncl G).point (ρ.point n)) ∧ Paired red x ρ d w := by
  refine ⟨full red hρ d,fun x => ?_⟩
  obtain ⟨n,w,hn,hi,ho,he⟩ := pair_lift red x hρ d
  exact ⟨n,w,hn,hi,ho,he,paired red x hρ d hn hi ho he⟩

end PhaseTwo.ManuscriptPicard
