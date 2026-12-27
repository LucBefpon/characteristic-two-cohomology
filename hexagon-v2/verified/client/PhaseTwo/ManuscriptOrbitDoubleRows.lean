import PhaseTwo.ManuscriptOrbitDoubleLift
import PhaseTwo.RepCFaceSplit

/-!
# Support in the intersection of a height layer and an order tail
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
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.Rep
open CharTwo.Extension.TangentAndRees.HeightFiltration


def leadingRow (r : Rows d J (lie red x)) (m : ℤ) :
    d.W (lie red x).rep m →ₗ[K] cartanFace d J :=
  r.equiv.toLinearMap.comp ((d.heightFiltration (lie red x)).term m)

theorem leadingRange (r : Rows d J (lie red x)) (m : ℤ) (c : cartanFace d J) :
    c ∈ LinearMap.range (leadingRow r m) ↔ faceHeightPart d J m c := by
  constructor
  · rintro ⟨a,rfl⟩
    exact (r.height m _).mpr ⟨a,rfl⟩
  intro hc
  obtain ⟨a,ha⟩ := (r.height m (r.equiv.symm c)).mp (by rw [AlgEquiv.apply_symm_apply];exact hc)
  exact ⟨a,(congrArg r.equiv ha).trans (r.equiv.apply_symm_apply c)⟩

def Matching (r : Rows d J (lie red x)) : Prop :=
  ∀ (n : ℕ) (z : d.GrW (lie red x)), faceDegreePart d J n (r.equiv z) ↔
    d.inducedPiece (lie red x) (Untwist.sub (polynomial red x n)) z

theorem leadingHomogeneous {r : Rows d J (lie red x)} (hd : Matching r)
    (m : ℤ) (n : ℕ) (a : d.W (lie red x).rep m)
    (ha : a.val ∈ (internal red x).degSpace n) :
    leadingRow r m a ∈ (sectionGrade d J).degSpace n := by
  rw [internal_space] at ha
  apply (degree_iff (faceDegreeGrading d J) n _).mpr
  apply (hd n ((d.heightFiltration (lie red x)).term m a)).mpr
  intro j
  by_cases h : j = m
  · subst j
    exact ⟨_,a.property,ha,((d.heightFiltration (lie red x)).component_term m a).symm⟩
  refine ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,?_⟩
  exact (map_zero ((d.heightFiltration (lie red x)).term j)).trans
    ((d.heightFiltration (lie red x)).component_other h a).symm

theorem lie_cutoff {r : Rows d J (lie red x)} (hd : Matching r) (m : ℤ) (q : ℕ)
    (c : cartanFace d J) :
    (∃ (a : Untwist K (lieRing red x)) (ha : a ∈ d.W (lie red x).rep m),
      a ∈ (internal red x).tail q ∧ r.equiv (d.leading (lie red x) m a ha) = c) ↔
    ∀ i : face d J, c.val.coeff i ≠ 0 → d.height i.val = m ∧ q ≤ d.degree i.val := by
  have hp (n : ℕ) (a : d.W (lie red x).rep m) :
      (internal red x).proj n a.val ∈ d.W (lie red x).rep m :=
    (d.split (lie red x).rep).level_map (d.split (lie red x).rep)
      ((internal red x).proj n) (proj_act red x n) a.property
  have h := filtered_lift (leadingRow r m) hp (leadingHomogeneous hd m) q c
  rw [leadingRange] at h
  have hc : c ∈ (sectionGrade d J).tail q ↔
      ∀ i : face d J, d.degree i.val < q → c.val.coeff i = 0 := cutoff d J q c
  rw [hc] at h
  constructor
  · rintro ⟨a,ha,hq,he⟩ i hi
    obtain ⟨hh,hl⟩ := h.mp ⟨⟨a,ha⟩,hq,he⟩
    exact ⟨by_contra fun hn => hi (hh i hn),le_of_not_gt fun hn => hi (hl i hn)⟩
  intro hg
  obtain ⟨a,ha,he⟩ := h.mpr ⟨fun i hi => by_contra fun hn => hi (hg i hn).1,
    fun i hi => by_contra fun hn => (not_lt_of_ge (hg i hn).2) hi⟩
  exact ⟨a.val,a.property,ha,he⟩

end PhaseTwo.ManuscriptOrbit.Double
