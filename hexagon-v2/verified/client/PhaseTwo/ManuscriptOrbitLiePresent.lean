import PhaseTwo.ManuscriptOrbitLieFixed

/-!
# Presenting the coordinate and normalized Lie orbit rings

The subalgebra of K[Y] given by pullback along the orbit morphism
is canonically the coordinate algebra defined by the orbit ideal.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.AstraSprint.TheoremD _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen

variable (redY : Y.Reductive) (y : Null Y)

omit [IsAlgClosed K] in
theorem ordinary_ft : Algebra.FiniteType K (ordinary redY y) := by
  let : Algebra.FiniteType K Y.Cone :=
    Algebra.FiniteType.of_surjective _ Y.polyD.restrict_surjective
  exact Algebra.FiniteType.of_surjective _ (pull redY y).rangeRestrict_surjective

theorem normal_ft : Algebra.FiniteType K (normal redY y) := by
  let : Algebra.FiniteType K Y.Cone :=
    Algebra.FiniteType.of_surjective _ Y.polyD.restrict_surjective
  let : Algebra.FiniteType K (Coord y.property) :=
    Algebra.FiniteType.of_surjective _ (quotient_surjective y.property)
  rw [← RingHom.finiteType_algebraMap,← (normalMap redY y).comp_algebraMap]
  exact (normalizes redY y).finite.finiteType.comp (RingHom.finiteType_algebraMap.mpr inferInstance)

def identify : Coord y.property ≃ₐ[K] ordinary redY y :=
  let i := ((normal redY y).val.comp (normalMap redY y)).codRestrict (ordinary redY y)
    fun b => (ordinary_iff redY y _).mpr ⟨b,rfl⟩
  AlgEquiv.ofBijective i ⟨fun _ _ he => (normalizes redY y).injective
    (Subtype.ext (congrArg (ordinary redY y).val he)),fun a =>
    let h := (ordinary_iff redY y _).mp a.property
    ⟨h.choose,Subtype.ext h.choose_spec⟩⟩

theorem identify_restrict (a : Y.Cone) :
    identify redY y (quotient y.property a) = (pull redY y).rangeRestrict a :=
  Subtype.ext (pulled_lie redY y a)

theorem normal_iff : IsIntegrallyClosed (Coord y.property) ↔
    normal redY y ≤ ordinary redY y := by
  have hn := normalizes redY y
  let := hn.domain
  let := hn.target
  let := hn.normal
  have he : Function.Surjective (normalMap redY y) ↔ IsIntegrallyClosed (Coord y.property) :=
    (Degree.surjective_iff _ hn.injective hn.squares).trans
      (and_iff_right ((Degree.degree_one_iff _ hn.injective).mpr hn.birational))
  rw [← he]
  constructor
  · intro h a ha
    obtain ⟨b,hb⟩ := h ⟨a,ha⟩
    exact (ordinary_iff redY y a).mpr ⟨b,congrArg Subtype.val hb⟩
  intro h a
  obtain ⟨b,hb⟩ := (ordinary_iff redY y a.val).mp (h a.property)
  exact ⟨b,Subtype.ext hb⟩

end PhaseTwo.ManuscriptOrbit.LieTranslation
