import PhaseTwo.RepFaceGood
import PhaseTwo.RepOrbitProjection
import PhaseTwo.OrbitFace

/-!
# Good filtration of normalized paired orbit closures

The group-side normalization is an equivariant algebra-module summand of
the untwist. The same normalization works for the cone whenever the
infinitesimal kernel test holds.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}
open _root_.PhaseTwo.DefectGood

open CharTwo.FamilyFields CharTwo.Vertex.FRegular PhaseTwo.Clauses

theorem orbit_normal_good (red : G.Reductive) (x : Null G) (d : F.Data) :
    ∃ Q : d.GoodFiltration (orbit_normal_action red x),
      Q.Rational (G.separating_of_smooth red.smooth) := by
  obtain ⟨J,⟨_,_,h⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨e⟩ := h.graded
  obtain ⟨u⟩ := h.upper
  obtain ⟨r⟩ := orbit_normal_split red x
  obtain ⟨hex,_⟩ := d.orbit_expansion red
  obtain ⟨Q⟩ := faceSummand_good u e r.retract (d.orderSectionData red) hex
  exact ⟨Q,Q.rational _⟩

theorem orbit_normal_finite (red : G.Reductive) (x : Null G) :
    Algebra.FiniteType K (orbit_normal red x) := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let : Algebra.FiniteType K (GroupCoord red x) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K _)
  rw [← RingHom.finiteType_algebraMap,← (group_inclusion red x).comp_algebraMap]
  exact (group_normalization red x).finite.finiteType.comp
    (RingHom.finiteType_algebraMap.mpr inferInstance)

theorem orbit_normal_strong (red : G.Reductive) (x : Null G) :
    StronglyFRegular (orbit_normal red x) := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨J,⟨_,_,h⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨r⟩ := orbit_normal_split red x
  let := (group_normalization red x).target
  let := orbit_normal_finite red x
  have hs := (SplittingDomain.of_stronglyFRegular h.ring.strong).of_equiv
    (Untwist.of K _).symm
  exact StronglyFRegular.of_affine K (r.strong hs.strong)

theorem orbit_normal_tight (red : G.Reductive) (x : Null G) :
    TightRegular (orbit_normal red x) :=
  tightRegular_of_splittingDomain (SplittingDomain.of_stronglyFRegular (orbit_normal_strong red x))

def GoodNormalization (d : F.Data) (X : G.AlgebraAction B) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (Z : G.AlgebraAction R) (i : B →ₐ[K] R),
    Normalizes X Z i ∧ Nonempty (d.GoodFiltration Z)

theorem group_orbit_good (red : G.Reductive) (x : Null G) (d : F.Data) :
    GoodNormalization d (groupAction red x) :=
  ⟨orbit_normal red x,inferInstance,inferInstance,orbit_normal_action red x,group_inclusion red x,
    group_normalization red x,⟨(orbit_normal_good red x d).choose⟩⟩

theorem kernel_implies_good (red : G.Reductive) (x : Null G) (d : F.Data)
    (hf : FixesKernelAt red x) :
    GoodNormalization d (closureAction red.smooth x.property) := by
  obtain ⟨i,hi,_⟩ := common_orbit_normalization red x hf
  exact ⟨orbit_normal red x,inferInstance,inferInstance,orbit_normal_action red x,i,hi,
    ⟨(orbit_normal_good red x d).choose⟩⟩


end PhaseTwo.Rep
