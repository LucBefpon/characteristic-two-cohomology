import PhaseTwo.ManuscriptPicardLabel
import SpringerSheafClasses
import SpringerCharacterModel

/-!
# Corollary 10.3 for the prescribed open label in characteristic two

Keep the given ambient flag and the specified cover. An arbitrary
maximal torus over the ambient one has the same functor of points by
Labels.Compatible.torus_eq. The canonical line below has the release's
module of global sections, with its weight tested on every algebra.
-/
noncomputable section
namespace SpringerOrbitPicard
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open _root_.PhaseTwo.Derived _root_.PhaseTwo.Normalize _root_.PhaseTwo.Manuscript.Descent
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Labels
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.AstraSprint.TheoremD CharTwo.PhaseTwo.AC
open SpringerAffine
open scoped Classical TensorProduct PhaseTwo.ManuscriptPicard.Unipotent SpringerCharacterModel
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Y : AffineGroup K A} {G : AffineGroup K C} {ρ : Y.Hom (Der G)}
    {F : Y.Flag} {H : G.Flag} {d : H.Data} {q : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {red : G.Reductive} {x : Null G}

def OrbitLines (red : G.Reductive) (x : Null G) (ρ : Y.Hom (Der G))
    (q : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  letI := (ManuscriptVolume.normal red x).target
  letI := (group_normalization red x).target
  Subsingleton (SheafClasses (ManuscriptVolume.S red x)) ∧
    ∃ (U : Y.SubgroupEquations)
      (ϕ : SheafClasses (orbit_normal red x) ≃* U.scheme.Hom (splitTorus K 1)),
      (∀ (R : Type) [CommRing R] [Algebra K R], U.points R = minus ρ F w R) ∧
      ∃ (κ : F.P) (ι : Type) (_ : Fintype ι) (L : LineSheaf (orbit_normal red x)),
        Nonempty (canonical K ι (orbit_normal red x) ≃ₗ[orbit_normal red x] LineSheaf.Γ L) ∧
        (2 : ℤ) • κ = (∑ b ∈ q.roots, b) ∧
        ringKrullDim (orbit_normal red x) = ↑(Fintype.card ι) ∧
        ∀ (R : Type) [CommRing R] [Algebra K R] (z : U.scheme.Point R),
          (SpringerCharacterModel.units K R ((ϕ (sheafClass L)).point z) : R) =
            (U.incl.point z).eval (F.T.charLift κ)

def FullLines (red : G.Reductive) (ρ : Y.Hom (Der G)) : Prop :=
  letI := (paired_domains red).2
  ∃ U : Y.SubgroupEquations,
    (∀ (R : Type) [CommRing R] [Algebra K R] (z : Y.Point R),
      z ∈ U.points R ↔ ρ.point z = 1 ∧ z^2 = 1) ∧
    Nonempty (SheafClasses G.Involutions ≃* U.scheme.Hom (splitTorus K 1))

omit [Algebra.FiniteType K A] in
theorem paired (h : PicPaired red x ρ q w) : OrbitLines red x ρ q w := by
  let := (ManuscriptVolume.normal red x).target
  let := (group_normalization red x).target
  obtain ⟨h₀,U,ϕ,hU,κ,ι,hι,k,hκ,hd,hk⟩ := h
  let := h₀
  obtain ⟨L,⟨e⟩⟩ := LineSheaf.sheaf_iff.mp k
  refine ⟨(globalSections _).injective.subsingleton,U,
    ((globalSections _).trans ϕ).trans (SpringerCharacterModel.characters _),
    hU,κ,ι,hι,L,⟨e⟩,hκ,hd,?_⟩
  intro R _ _ z
  rw [MulEquiv.trans_apply,MulEquiv.trans_apply,global_rep k e,
    SpringerCharacterModel.evaluate]
  exact hk R z

omit [Algebra.FiniteType K A] in
theorem full (h : PicFull red ρ) : FullLines red ρ := by
  let := (paired_domains red).2
  obtain ⟨U,hU,⟨ϕ⟩⟩ := h
  exact ⟨U,hU,⟨((globalSections _).trans ϕ).trans (SpringerCharacterModel.characters _)⟩⟩

theorem prescribed (red : G.Reductive) (hρ : SchemeCover ρ) (d : H.Data) :
    ∃ (F : Y.Flag) (q : F.Data) (j : H.P →ₗ[ℤ] F.P),
      Compatible ρ d q j ∧ FullLines red ρ ∧ ∀ x : Null G,
        (∃ (y : G.Point K) (w : H.P ≃ₗ[ℤ] H.P),
          H.Implements y w.toLinearMap ∧ OpenCell H (expPoint red x).val y) ∧
        ∀ (y : G.Point K) (w : H.P ≃ₗ[ℤ] H.P),
          H.Implements y w.toLinearMap → OpenCell H (expPoint red x).val y →
            ∃! v : F.P ≃ₗ[ℤ] F.P, (∀ a, j (w a) = v (j a)) ∧ OrbitLines red x ρ q v := by
  obtain ⟨F,q,j,h,hf,hl⟩ := corollary10_3_label red hρ d
  refine ⟨F,q,j,h,full hf,fun x => ⟨(hl x).1,?_⟩⟩
  intro y w hy ho
  obtain ⟨v,hv,hu,hp,_⟩ := (hl x).2 y w hy ho
  exact ⟨v,⟨hv,paired hp⟩,fun u hh => hu u hh.1⟩

#print axioms paired
#print axioms full
#print axioms prescribed
end SpringerOrbitPicard
