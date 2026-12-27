import PhaseTwo.OrbitUpper
import PhaseTwo.OrbitGood
import PhaseTwo.OrbitLift
import PhaseTwo.ClausesRegular

/-!
# Face filtration and singularities on both orbit closures

The two untwists are computed with a common face for every flag. The
height comparison records the group action on each section. Dimension
and singularity assertions are also given on the invariant algebras
before untwisting.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines PhaseTwo.Clauses
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
universe u

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}

structure RegularRing (K C : Type) [Field K] [CommRing C] [Algebra K C] (n : ℕ) : Prop where
  domain : IsDomain C
  finite : Algebra.FiniteType K C
  normal : IsIntegrallyClosed C
  gorenstein : Gorenstein C
  strong : StronglyFRegular C
  tight : TightRegular.{u} C
  dimension : ringKrullDim C = ↑n

structure FaceConclusion (red : G.Reductive) (d : F.Data) (J : Finset F.P)
    (Y : G.AlgebraAction C) (f : Untwist K G.H →ₐ[K] Untwist K Y.firstInvariants) : Prop where
  survives : ∀ u : d.UpperIso (G.cupUntwist red.smooth),
    ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ face d J
  projection : ∀ (u : d.UpperIso (G.cupUntwist red.smooth))
    (v : d.HeightIso (G.cupUntwist red.smooth)),
    RestrictionResult d (G.cupUntwist red.smooth) (firstUntwist Y red.smooth) u v f
  upper : Nonempty (Upper d J (firstUntwist Y red.smooth))
  graded : Nonempty (Rows d J (firstUntwist Y red.smooth))
  good : Nonempty (d.GoodFiltration (firstUntwist Y red.smooth))
  ring : RegularRing.{u} K Y.firstInvariants (D_J d J)
  actual : RegularRing.{u} K Y.lieInvariants (D_J d J)
  dimension : ringKrullDim C = ↑(D_J d J)

omit [Algebra.FiniteType K A] in
theorem untwist_regular (Y : G.AlgebraAction C) (n : ℕ)
    (hc : Algebra.FiniteType K Y.firstInvariants)
    (hn : IsIntegrallyClosed (Untwist K Y.firstInvariants))
    (hg : Gorenstein (Untwist K Y.firstInvariants))
    (hs : StronglyFRegular (Untwist K Y.firstInvariants))
    (hd : ringKrullDim (Untwist K Y.firstInvariants) = ↑n) :
    RegularRing.{u} K Y.firstInvariants n := by
  let e := Untwist.of K Y.firstInvariants
  have h := (SplittingDomain.of_stronglyFRegular hs).of_equiv e
  let := h.domain
  exact ⟨h.domain,hc,IsIntegrallyClosed.of_equiv e.symm,gorenstein_equiv e.symm hg,
    StronglyFRegular.of_affine K h.strong,tightRegular_of_splittingDomain h,
    (ringKrullDim_eq_of_ringEquiv e).trans hd⟩

theorem face_conclusion [IsDomain C] (red : G.Reductive) (Y : G.AlgebraAction C)
    {f : Untwist K G.H →ₐ[K] Untwist K Y.firstInvariants}
    (he : PointEquivariant (G.cupUntwist red.smooth) (firstUntwist Y red.smooth) f)
    (h : HaboushPowerLift d (G.cupUntwist red.smooth) (firstUntwist Y red.smooth) f)
    (hfin : Algebra.FiniteType K Y.firstInvariants) (hj : OppositionStable d J)
    (hf : ∀ u : d.UpperIso (G.cupUntwist red.smooth),
      ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ face d J) :
    FaceConclusion.{u} red d J Y f := by
  let : IsDomain (Untwist K Y.firstInvariants) := inferInstanceAs (IsDomain Y.firstInvariants)
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  obtain ⟨v⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.height
  obtain ⟨_,_,exp,_⟩ := reductive_root_hypotheses d red
  obtain ⟨r,_⟩ := rows red u v he h hj (hf u)
  let H := restriction_face_transfer red u v he h hj (hf u)
  have hr : RegularRing.{u} K Y.firstInvariants (D_J d J) :=
    untwist_regular Y _ hfin (filtered_face_normal d J red hj H)
      (filtered_face_gorenstein d J red hj H) (filtered_face_stronglyFRegular d J red hj H)
      (filtered_face_dim d J red hj H)
  refine ⟨hf,fun p q => prop_restriction_general red p q he h,upper u he (hf u) h,
    ⟨r⟩,r.good exp,hr,by rw [← Y.first_eq_lie]; exact hr,?_⟩
  exact (dim_eq_of_squares_inclusion Y.firstInvariants.val Subtype.val_injective
    (fun b => ⟨⟨_,Y.squares_le (sq_mem K b)⟩,rfl⟩)).trans hr.dimension

theorem survives_all {R : Type} [CommRing R] [Algebra K R] (red : G.Reductive)
    (f : Untwist K G.H →ₐ[K] R)
    (u : d.UpperIso (G.cupUntwist red.smooth))
    (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ face d J)
    (v : d.UpperIso (G.cupUntwist red.smooth)) (i : d.Λ) :
    i ∈ survivingWeights v f ↔ i.val ∈ face d J := by
  rw [← hf]
  have hm (a b : d.UpperIso (G.cupUntwist red.smooth))
      (hi : i ∈ survivingWeights a f) : i ∈ survivingWeights b f := by
    intro hz
    apply hi
    rw [upperFixed_eq_smul_highestVec b (highestVec_weight a i),Subalgebra.coe_smul,
      map_smul,hz,smul_zero]
  exact ⟨hm v u,hm u v⟩

theorem paired_face (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃! J : Finset F.P, OppositionStable d J ∧
      FaceConclusion.{u} red d J (lieAct red x) (lieU red x) ∧
      FaceConclusion.{u} red d J (groupAction red x) (groupU red x) := by
  let := coord_domain red x
  let := group_domain red x
  let := ((CharTwo.theoremA K).at_group G red).cohomology_ring.finite
  let : IsDomain (Untwist K (lieRing red x)) := inferInstanceAs (IsDomain (lieRing red x))
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  obtain ⟨h,hd,exp,⟨rep⟩⟩ := reductive_root_hypotheses d red
  obtain ⟨J,⟨hj,hf⟩,hu⟩ :=
    survivingWeights_eq_face_of_domain h hd (h.opposes exp) rep u (lieU red x)
  have hl := survives_all red (lieU red x) u hf
  have hg (v : d.UpperIso (G.cupUntwist red.smooth)) (i : d.Λ) :
      i ∈ survivingWeights v (groupU red x) ↔ i.val ∈ face d J := by
    rw [← survive_quotients v (untwist_ker red x)]
    exact hl v i
  exact ⟨J,⟨hj,face_conclusion red _ (lieU_equiv red x) (lift_lie red d x)
    (Algebra.FiniteType.of_surjective _ (cupL_surj red x)) hj hl,
    face_conclusion red _ (groupU_equiv red x) (lift_group red d x)
      (Algebra.FiniteType.of_surjective _ (cupG_surj red x)) hj hg⟩,
    fun J' h' => hu J' ⟨h'.1,h'.2.1.survives u⟩⟩

end
end PhaseTwo.Orbit
