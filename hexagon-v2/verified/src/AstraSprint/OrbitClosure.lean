import AstraSprint.OrbitPoincare
import Extension.Splitting

/-!
# From a representative to the actual orbit closure

We descend the rational action to the quotient by functions vanishing
on the orbit. The point, stabilizer and differential are those of the
given representative in the Lie algebra. A geometric density test and
a character test on the representative suffice to recover the face,
surjectivity and all assertions of the Hilbert numerator theorem.
-/

noncomputable section

namespace CharTwo.AstraSprint.Orbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Lattice
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Transfer
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {x : G.lie}

abbrev Coord (hx : G.rsq x = 0) := G.Cone ⧸ orbitClosureIdeal G x hx

def quotient (hx : G.rsq x = 0) : G.Cone →ₐ[K] Coord hx :=
  Ideal.Quotient.mkₐ K _

omit [IsAlgClosed K] in
theorem quotient_surjective (hx : G.rsq x = 0) : Function.Surjective (quotient hx) :=
  Ideal.Quotient.mkₐ_surjective K _

omit [IsAlgClosed K] in
theorem quotient_zero (hx : G.rsq x = 0) (f : G.Cone) :
    quotient hx f = 0 ↔ f ∈ orbitClosureIdeal G x hx :=
  Ideal.Quotient.eq_zero_iff_mem

def atRep (hx : G.rsq x = 0) : Coord hx →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (coneEval x hx) fun _ hf =>
    hf ⟨x, hx⟩ ⟨1, Subtype.ext (localAd_one x)⟩

omit [IsAlgClosed K] in
theorem atRep_quotient (hx : G.rsq x = 0) (f : G.Cone) :
    atRep hx (quotient hx f) = coneEval x hx f := rfl

omit [IsAlgClosed K] in
theorem quotient_orbit_iff (s : G.Smooth) (hx : G.rsq x = 0) (f : G.Cone) :
    quotient hx f = 0 ↔
      ∀ g : G.Point K, g.eval ((G.coneAction s).orbitAt (coneEval x hx) f) = 0 := by
  rw [quotient_zero]
  constructor
  · intro hf g
    have h' : G.rsq (localAd g x) = 0 := by rw [localAd_sq, hx, map_zero]
    have hh := hf ⟨_, h'⟩ ⟨g, rfl⟩
    change coneEval _ h' f = 0 at hh
    rwa [orbitAt_eval, ← AlgHom.comp_apply, ← coneEval_translate s x hx g h' rfl]
  · rintro hf _ ⟨g, rfl⟩
    have he := hf g
    rw [orbitAt_eval] at he
    exact (DFunLike.congr_fun (coneEval_translate s x hx g _ rfl) f).trans he

theorem closure_action_exists (s : G.Smooth) (hx : G.rsq x = 0) :
    ∃ Y : G.AlgebraAction (Coord hx), (G.coneAction s).Equivariant Y (quotient hx) := by
  let X := G.coneAction s
  let S := LinearMap.ker (quotient hx).toLinearMap
  have ht : Symbol.Weights.Stable X.rep.onPoints S := by
    intro g f hf
    rw [X.act_rep]
    apply (quotient_orbit_iff s hx _).mpr
    intro a
    have he := (quotient_orbit_iff s hx f).mp hf (g⁻¹ * a)
    rw [orbitAt_eval, mul_inv_rev, inv_inv, X.act_mul] at he
    rwa [orbitAt_eval]
  apply AlgebraAction.exists_of_surjective _ _ (quotient_surjective hx)
  intro u f hf
  exact Representation.stable_of_points (G.separating_of_smooth s) X.rep S ht hf u

def closureAction (s : G.Smooth) (hx : G.rsq x = 0) : G.AlgebraAction (Coord hx) :=
  (closure_action_exists s hx).choose

theorem closure_equivariant (s : G.Smooth) (hx : G.rsq x = 0) :
    (G.coneAction s).Equivariant (closureAction s hx) (quotient hx) :=
  (closure_action_exists s hx).choose_spec

theorem closure_stabilizer (s : G.Smooth) (hx : G.rsq x = 0) (g : G.Point K) :
    g ∈ (closureAction s hx).stabilizer (atRep hx) ↔ localAd g x = x := by
  rw [← CharTwo.Extension.Splitting.mem_cone_stabilizer_iff s hx, mem_stabilizer,
    mem_stabilizer]
  have he (f : G.Cone) := Equivariant.on_act (closure_equivariant s hx) g f
  constructor
  · intro h
    apply AlgHom.ext
    intro f
    have hh := DFunLike.congr_fun h (quotient hx f)
    rw [AlgHom.comp_apply, he] at hh
    exact hh
  · intro h
    apply AlgHom.ext
    intro z
    obtain ⟨f, rfl⟩ := quotient_surjective hx z
    rw [AlgHom.comp_apply, he]
    exact DFunLike.congr_fun h f

theorem closure_differential_rank (s : G.Smooth) (hx : G.rsq x = 0) :
    Module.finrank K (LinearMap.range ((closureAction s hx).orbitDifferential (atRep hx))) =
      Module.finrank K (LinearMap.range ((G.coneAction s).orbitDifferential (coneEval x hx))) := by
  let _ := G.finite_lie
  let D := (closureAction s hx).orbitDifferential (atRep hx)
  let E := (G.coneAction s).orbitDifferential (coneEval x hx)
  have he (v : G.lie) (f : G.Cone) : D v (quotient hx f) = E v f := by
    unfold D E
    rw [orbitDifferential_apply, Equivariant.on_rep (closure_equivariant s hx)]
    rfl
  have hk : LinearMap.ker D = LinearMap.ker E := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro h
      apply LinearMap.ext
      intro f
      rw [← he, h, LinearMap.zero_apply, LinearMap.zero_apply]
    · intro h
      apply LinearMap.ext
      intro z
      obtain ⟨f, rfl⟩ := quotient_surjective hx z
      rw [he, h, LinearMap.zero_apply, LinearMap.zero_apply]
  have h := D.finrank_range_add_finrank_ker
  rw [hk] at h
  exact Nat.add_right_cancel (h.trans E.finrank_range_add_finrank_ker.symm)

def Scalable (x : G.lie) : Prop :=
  ∀ c : Kˣ, ∃ g : G.Point K, localAd g x = (c : K) • x

theorem closure_homogeneous (hx : G.rsq x = 0) (hs : Scalable x) :
    IsHomogeneousConeIdeal G (RingHom.ker (quotient hx).toRingHom) := by
  have he : RingHom.ker (quotient hx).toRingHom = orbitClosureIdeal G x hx := by
    ext f
    exact quotient_zero hx f
  rw [he]
  exact (isDilationStable_iff_isHomogeneous G _).mp
    (orbitClosureIdeal_dilationStable_of_scaling G hx hs)

def BorelDenseAt (s : G.Smooth) (F : G.Flag) (hx : G.rsq x = 0) : Prop :=
  ∀ f : G.Cone,
    let a := (G.coneAction s).orbitAt (coneEval x hx) f
    (∀ u ∈ F.U, ∀ t ∈ F.T.τ.range, (u⁻¹ * t⁻¹).eval a = 0) →
      ∀ g : G.Point K, g.eval a = 0

theorem closure_borel {s : G.Smooth} {hx : G.rsq x = 0} (h : BorelDenseAt s F hx) :
    (closureAction s hx).BorelOrbit (atRep hx) F := by
  intro b hb
  obtain ⟨f, rfl⟩ := quotient_surjective hx b
  apply (quotient_orbit_iff s hx f).mpr
  apply h f
  intro u hu t ht
  have e := hb u hu t ht
  change (u⁻¹ * t⁻¹).eval ((closureAction s hx).orbitAt (atRep hx) (quotient hx f)) = 0 at e
  rw [orbitAt_eval, Equivariant.on_act (closure_equivariant s hx)] at e
  rwa [orbitAt_eval]

/-- Characters of highest lines nonzero at the point detect the torus
action on the point. No face is supplied as input. -/
def TorusDetected (s : G.Smooth) (d : F.Data) (hx : G.rsq x = 0) : Prop :=
  ∀ t : TorusPoints K F.rank,
    (∀ (a : F.P) (v : (G.cupUntwist s).upperFixed F),
      v.val ∈ d.weight (G.cupUntwist s).rep a →
      coneEval x hx (G.evalH v.val.val) ≠ 0 → character a t = 1) →
    localAd (F.T.τ t) x = x

/-- The face and grading are constructed on the actual orbit closure. -/
def Covered (red : G.Reductive) (d : F.Data) (hx : G.rsq x = 0) : Prop :=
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
      Numerator d J red Y y (locusGrading (quotient hx) (quotient_surjective hx) hc) L

set_option synthInstance.maxHeartbeats 200000 in
theorem covered_of_detected (red : G.Reductive) (d : F.Data) (hx : G.rsq x = 0)
    (hs : Scalable x) (hb : BorelDenseAt red.smooth F hx) (ht : TorusDetected red.smooth d hx) :
    Covered red d hx := by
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
  exact ⟨J, hJ, hface, hsurj, row, hc, L, num⟩

end CharTwo.AstraSprint.Orbit
