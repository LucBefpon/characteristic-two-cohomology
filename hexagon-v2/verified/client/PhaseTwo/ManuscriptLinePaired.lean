import PhaseTwo.ManuscriptLineLaw
import PhaseTwo.ManuscriptPicardPackage
import PhaseTwo.ManuscriptPicardNatural

/-! # Picard groups and the canonical bundle on the orbit closures -/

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

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

variable {ρ : Y.Hom (Der G)}

open Lines Unipotent

/-- The canonical bundle on the normalized group orbit closure is a
tensor-invertible module. Its image character on the scheme intersection
is the restriction of the half-sum of the positive roots. -/
def PicPaired (red : G.Reductive) (x : Null G) (ρ : Y.Hom (Der G))
    (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  letI := (ManuscriptVolume.normal red x).target
  letI := (group_normalization red x).target
  Subsingleton (Lines.Pic (ManuscriptVolume.S red x)) ∧
    ∃ (U : Y.SubgroupEquations)
      (ϕ : Lines.Pic (orbit_normal red x) ≃* U.scheme.NaturalCharacter),
      (∀ (R : Type) [CommRing R] [Algebra K R], U.points R = minus ρ F w R) ∧
      ∃ (κ : F.P) (ι : Type) (_ : Fintype ι)
        (h : Line (orbit_normal red x) (canonical K ι (orbit_normal red x))),
        (2 : ℤ) • κ = (∑ b ∈ d.roots, b) ∧
        ringKrullDim (orbit_normal red x) = ↑(Fintype.card ι) ∧
        ∀ (R : Type) [CommRing R] [Algebra K R] (z : U.scheme.Point R),
          ((ϕ (Lines.mk h)).hom R z : R) = (U.incl.point z).eval (F.T.charLift κ)

theorem Paired.pic (h : Paired red x ρ d w) : PicPaired red x ρ d w := by
  let := (ManuscriptVolume.normal red x).target
  let := (group_normalization red x).target
  obtain ⟨h₀,U,ϕ,hU,κ,ι,hι,I,hd,hr,⟨e⟩,hk⟩ := h
  let ht := line_iff.mpr (show ∃ J : Grading.FractionUnits (orbit_normal red x),
    Nonempty (canonical K ι (orbit_normal red x) ≃ₗ[orbit_normal red x] J.val) from ⟨I,⟨e.symm⟩⟩)
  refine ⟨(picClass _).injective.subsingleton, U,
    ((picClass _).trans ϕ).trans (naturalCharacters _),hU,κ,ι,hι,ht,hd,hr,?_⟩
  intro R _ _ z
  have hv : picClass _ (Lines.mk ht) = Grading.classMap I := value ht (I := I) e.symm
  simp only [MulEquiv.trans_apply,hv,naturalCharacters_eval,hk]
  rfl

def PicFull (red : G.Reductive) (ρ : Y.Hom (Der G)) : Prop :=
  letI := (paired_domains red).2
  ∃ U : Y.SubgroupEquations,
    (∀ (R : Type) [CommRing R] [Algebra K R] (z : Y.Point R),
      z ∈ U.points R ↔ ρ.point z = 1 ∧ z^2 = 1) ∧
    Nonempty (Lines.Pic G.Involutions ≃* U.scheme.NaturalCharacter)

theorem Full.pic (h : Full red ρ) : PicFull red ρ := by
  let := (paired_domains red).2
  obtain ⟨U,hU,⟨e⟩⟩ := h
  exact ⟨U,hU,⟨((picClass _).trans e).trans (naturalCharacters _)⟩⟩

end PhaseTwo.ManuscriptPicard
