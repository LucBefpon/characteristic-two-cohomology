import PhaseTwo.RepCFaceDegree
import PhaseTwo.OrbitFieldRegular
import CharTwo.FamilyFieldsTotal

/-!
# The ring assertions in Proposition 9.8

The two Frobenius statements use splittings at every nonzero element
and tight closure for arbitrary modules, also over residue fields.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

structure Properties (K R : Type) [Field K] [CommRing R] [Algebra K R] : Prop where
  ring : RingConclusion K R
  split : SplittingDomain R

namespace Properties

universe u

theorem tight (h : Properties K R) : TightRegular.{u} R :=
  tightRegular_of_splittingDomain h.split

theorem strong [CharP K 2] [IsAlgClosed K] (h : Properties K R) : StronglyFRegular R := by
  let := h.ring.finite
  let := h.ring.domain
  exact StronglyFRegular.of_affine K h.split.strong

theorem fromRegular {n : ℕ} (h : RegularRing.{u} K R n) : Properties K R :=
  ⟨⟨h.finite,h.domain,h.normal,h.gorenstein⟩,SplittingDomain.of_stronglyFRegular h.strong⟩

theorem of_equiv (e : S ≃ₐ[K] R) (h : Properties K R) : Properties K S :=
  ⟨ringConclusion_of_algEquiv e h.ring,h.split.of_equiv e.toRingEquiv⟩

theorem of_ring [Algebra.FiniteType K S] (e : S ≃+* R) (h : Properties K R) :
    Properties K S := by
  let := h.ring.normal
  let hs := h.split.of_equiv e
  exact ⟨⟨inferInstance,hs.domain,IsIntegrallyClosed.of_equiv e.symm,
    gorenstein_equiv e h.ring.gorenstein⟩,hs⟩

theorem poly (h : Properties K R) (hg : Gorenstein (Polynomial R)) :
    Properties K (Polynomial R) := by
  let := h.ring.domain
  let := h.ring.finite
  let := h.split.char
  have hs := strong_polynomial h.split.strong
  exact ⟨⟨inferInstance,inferInstance,strong_isIntegrallyClosed hs,hg⟩,
    SplittingDomain.of_strong hs⟩

theorem descend {C : Type} [CommRing C] [Algebra L C] {i : R →+* C}
    (e : Scalar.Extends K L i) (h : Properties L C) : Properties K R :=
  ⟨h.ring.descend e.equiv,h.split.descend_extends e⟩

end Properties

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.Rep

theorem sections (red : G.Reductive) (hj : OppositionStable d J) :
    Properties K (cartanFace d J) := by
  have hr : J ⊆ d.roots := hj.1.trans fun _ h => (mem_simpleRoots.mp h).1
  exact ⟨⟨cartanFace_finiteType d red hr,cartanFace_domain d red,
    cartanFace_normal d red hr,cartanFace_gorenstein d J red hj⟩,
    SplittingDomain.of_stronglyFRegular (cartanFace_stronglyFRegular d red hr)⟩

variable {W : Increasing K R}

theorem filtered (red : G.Reductive) (hj : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : Properties K R := by
  have hr : J ⊆ d.roots := hj.1.trans fun _ h => (mem_simpleRoots.mp h).1
  exact ⟨⟨filtered_face_finiteType d J red hr E,filtered_face_domain d J red E,
    filtered_face_normal d J red hj E,filtered_face_gorenstein d J red hj E⟩,
    SplittingDomain.of_stronglyFRegular (filtered_face_stronglyFRegular d J red hj E)⟩

theorem rees (red : G.Reductive) (hj : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : Properties K W.rees := by
  have hr : J ⊆ d.roots := hj.1.trans fun _ h => (mem_simpleRoots.mp h).1
  exact ⟨⟨filtered_rees_finiteType d J red hr E,filtered_rees_domain d J red E,
    filtered_rees_normal d J red hj E,filtered_rees_gorenstein d J red hj E⟩,
    SplittingDomain.of_stronglyFRegular (filtered_rees_stronglyFRegular d J red hj E)⟩

end PhaseTwo.ManuscriptOrbit.Double
