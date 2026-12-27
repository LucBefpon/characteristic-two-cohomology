import PhaseTwo.ManuscriptDegreesFamily
import PhaseTwo.RepDetected
import PhaseTwo.RepRankTransport

/-! # Generic linear normalization, perfect multiplication and defect on every orbit closure -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Generic
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Normalize
open CharTwo.Extension2C.PoincareAlgebra MvPolynomial

open CharTwo.AffineGroup.AlgebraAction CharTwo.Lattice
open CharTwo.Vertex.Transfer CharTwo.AstraSprint.Orbit
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Extension2C.PoincareOrbits
variable {K A S : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)
  {Y : G.AlgebraAction S} {y : S →ₐ[K] K} {H : ℤ → S → Prop} 

open CharTwo.AstraSprint.Lines PhaseTwo.Rep

variable {x : G.lie}

/-- The actual orbit-closure conclusions with genericity of the chosen forms. -/
def GeneralCovered (red : G.Reductive) (d : F.Data) (hx : G.rsq x = 0) : Prop :=
  let Y := closureAction red.smooth hx
  let y := atRep hx
  let res := restrictU (closure_equivariant red.smooth hx)
  ∃ J : Finset F.P, OppositionStable d J ∧
    (∀ u : d.UpperIso (G.cupUntwist red.smooth),
      ∀ i : d.Λ, i ∈ survivingWeights u res ↔ i.val ∈ face d J) ∧
    Function.Surjective res ∧
    Y.OrbitRow y (AlgHom.id K Y.firstInvariants) F (D_J d J) ∧
    ∃ (hc : IsHomogeneousConeIdeal G (RingHom.ker (quotient hx).toRingHom))
      (L : Grading (algebraMap K Y.firstInvariants) (firstPart Y (quotient hx))),
      Numerator d J red Y y (locusGrading (quotient hx) (quotient_surjective hx) hc) L ∧
      General d J (locusGrading (quotient hx) (quotient_surjective hx) hc) Y L

set_option synthInstance.maxHeartbeats 200000 in
theorem general_of_detected (red : G.Reductive) (d : F.Data) (hx : G.rsq x = 0)
    (hs : Scalable x) (hb : BorelDenseAt red.smooth F hx) (ht : TorusDetected red.smooth d hx) :
    GeneralCovered red d hx := by
  let _ := red.domain
  let Y := closureAction red.smooth hx
  have e : (G.coneAction red.smooth).Equivariant Y (quotient hx) :=
    closure_equivariant red.smooth hx
  let res := restrictU e
  have hB := closure_borel hb
  let _ := Function.Injective.isDomain (Y.orbitAt (atRep hx)) hB.detects.injective
  let _ : IsDomain (Untwist K Y.firstInvariants) := inferInstanceAs (IsDomain Y.firstInvariants)
  obtain ⟨u⟩ := (theoremB K G red F d).cohomology_weights.upper
  obtain ⟨h, hd, exp, ⟨rep⟩⟩ := reductive_root_hypotheses d red
  obtain ⟨J, ⟨hJ, hf⟩, _⟩ := survivingWeights_eq_face_of_domain h hd (h.opposes exp) rep u res
  have hT : ∀ t ∈ torusFaceKernel d J, F.T.τ t ∈ Y.stabilizer (atRep hx) := by
    intro t hmem
    apply (closure_stabilizer red.smooth hx _).mpr
    apply ht t
    intro a v hw hn
    have hv : res v.val ≠ 0 := by
      intro hz
      have he := congrArg (fun z : Untwist K Y.firstInvariants => atRep hx z.val.val) hz
      exact hn (he.trans (map_zero (atRep hx)))
    let i : d.Λ := ⟨a, upperFixed_weight_mem_Λ u hw (fun h' => hv (by rw [h', map_zero]))⟩
    have hi : i ∈ survivingWeights u res := by
      change res (highestVec u i).val ≠ 0
      intro hz
      apply hv
      rw [upperFixed_eq_smul_highestVec u (lam := i) (x := v) hw, Subalgebra.coe_smul,
        map_smul, hz, smul_zero]
    exact (character_eq_one_on_torusFaceKernel_iff J a).mpr
      (face_subset_faceLattice d J ((hf i).mp hi)) t hmem
  let δ : face d J := ⟨deltaFace d J, (deltaFace_mem_face h hd (h.opposes exp) hJ).1⟩
  let i := faceToΛ d J δ
  have hδ : DeltaSurvives d J (G.cupUntwist red.smooth) res :=
    ⟨highestVec u i, highestVec_weight u i, (hf i).mpr δ.property⟩
  have hc := closure_homogeneous hx hs
  obtain ⟨hface, hsurj, row, L, num⟩ :=
    poincare_of_open red hJ e (quotient_surjective hx) hc hB hT hδ
  obtain ⟨hhab,hf'⟩ := open_lift_and_face red hJ u (restrictU_equivariant e) hB hT hδ
  obtain ⟨_,⟨T⟩⟩ := face_split red e (quotient_surjective hx) hc u hhab hJ hf'
  let _ : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let _ : Algebra.FiniteType K (Coord hx) := Algebra.FiniteType.of_surjective _ (quotient_surjective hx)
  have hg := general_of_row d J red hJ _ (locus_standard _ (quotient_surjective hx) hc) L T row
  exact ⟨J, hJ, hface, hsurj, row, hc, L, num, hg.2⟩

omit [IsAlgClosed K] in
theorem same_closure (x : Null G) (g : G.Point K) :
    orbitClosureIdeal G (tr x g).val (tr x g).property = orbitClosureIdeal G x.val x.property := by
  unfold orbitClosureIdeal
  apply congrArg (coneVanishingIdeal G)
  apply Set.ext
  intro y
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u*g,Subtype.ext (localAd_mul u g x.val)⟩
  rintro ⟨u,rfl⟩
  refine ⟨u*g⁻¹,Subtype.ext ?_⟩
  change localAd (u*g⁻¹) (localAd g x.val) = localAd u x.val
  rw [←localAd_mul,inv_mul_cancel_right]

theorem orbit_numerator (red : G.Reductive) (x : Null G) :
    ∃ g : G.Point K, GeneralCovered red d (tr x g).property ∧
      orbitClosureIdeal G (tr x g).val (tr x g).property = orbitClosureIdeal G x.val x.property ∧
      ∀ m, defect m (closureAction red.smooth (tr x g).property) (atRep (tr x g).property) =
        defect m (closureAction red.smooth x.property) (atRep x.property) := by
  obtain ⟨g,hb,ht⟩ := exists_detected red d x
  refine ⟨g,general_of_detected red d _ (scalable red (tr x g).property) hb ht,same_closure x g,?_⟩
  intro m
  unfold defect
  rw [closure_differential_rank,closure_differential_rank,
    cone_rank_conjugate red.smooth (tr x g).property x.property g rfl]

end Generic

end
end PhaseTwo.ManuscriptDegrees
