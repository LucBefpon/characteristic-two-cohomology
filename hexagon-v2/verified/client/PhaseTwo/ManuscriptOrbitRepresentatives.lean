import PhaseTwo.ManuscriptOrbitTransport
import PhaseTwo.ManuscriptOrbitDegree
import PhaseTwo.RepMotion
import PhaseTwo.OrbitOrder

/-!
# Open representatives and the two scheme intersections

Both sides use the reduced stabilizer inside the ambient group. The
right hand side is the closed subgroup with geometric points T_J U_J,
where the torus is cut out by the face lattice and U_J is generated
by the positive root parameters on J.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Highest
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart
open scoped Pointwise

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 160000

universe v
variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n m b : G.Point K}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P} {J : Finset F.P}
    {red : G.Reductive} {x : Null G}

abbrev torusOn (d : F.Data) (J : Finset F.P) := (torusFaceKernel d J).map F.T.τ

omit [Algebra.FiniteType K A] in
theorem torus_on (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (he : antiFixed w = faceLattice d J) : fixed_torus F n = torusOn d J := by
  ext g
  constructor
  · intro hg
    have hm := (norm_points hn hi).ge hg
    obtain ⟨t,rfl⟩ := hm
    obtain ⟨u,hu,hc⟩ := hn t
    refine ⟨t*u,?_,by dsimp only; rw [hu,map_mul]⟩
    intro a ha
    rw [← he,mem_antiFixed] at ha
    rw [ringCharacter_eq_character,character_mul,← hc,LinearEquiv.coe_coe,ha,
      character_neg,mul_inv_cancel]
  rintro ⟨t,ht,rfl⟩
  refine ⟨⟨t,rfl⟩,fixed_iff.mpr ?_⟩
  obtain ⟨u,hu,hc⟩ := hn t
  rw [hu]
  apply congrArg F.T.τ
  apply character_separates_points
  intro a
  have hw := w.symm_apply_apply a
  rw [action_involutive hn ((invol_iff _).mp hi)] at hw
  have ha : w a - a ∈ faceLattice d J := by
    rw [← he,mem_antiFixed,map_sub,hw,neg_sub]
  have h := ht _ ha
  rw [ringCharacter_sub,ringCharacter_eq_character,ringCharacter_eq_character,
    mul_inv_eq_one] at h
  exact (hc a).symm.trans h

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem torus_product (d : F.Data) (J : Finset F.P) :
    ((torusOn d J ⊔ upperOn d J : Subgroup (G.Point K)) : Set (G.Point K)) =
      (torusOn d J : Set (G.Point K)) * (upperOn d J : Set (G.Point K)) :=
  (upperOn_torus d J (S := torusOn d J) (by rintro _ ⟨t,_,rfl⟩; exact ⟨t,rfl⟩)).product

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem open_translate (hb : b ∈ F.plus) (he : b*m*b⁻¹ = n) (ho : OpenAt F n) :
    OpenAt F m := by
  obtain ⟨a,ha,h⟩ := ho
  refine ⟨(conjugate b⁻¹).pull a,?_,?_⟩
  · rwa [← Hom.point_eval,conjugate_at,inv_inv,he]
  intro z hz hv
  rw [← Hom.point_eval,conjugate_at,inv_inv] at hv
  have hc : IsConj n (b*z*b⁻¹) :=
    (isConj_iff.mpr ⟨b,he⟩).symm.trans (hz.trans (isConj_iff.mpr ⟨b,rfl⟩))
  obtain ⟨u,hu,hg⟩ := h _ hc hv
  refine ⟨b⁻¹*u*b,F.plus.mul_mem (F.plus.mul_mem (F.plus.inv_mem hb) hu) hb,?_⟩
  calc
    _ = b⁻¹ * (u * (b*m*b⁻¹) * u⁻¹) * b := by group
    _ = z := by rw [he,hg]; group

theorem open_lift (red : G.Reductive) (d : F.Data) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (hm : F.Implements m w.toLinearMap)
    (hj : m^2 = 1) : IsConj n m ∧ OpenAt F m := by
  obtain ⟨t,ht,he⟩ := conjugate_lifts_by_torus red d hn hm
    ((invol_iff _).mp hi) ((invol_iff _).mp hj)
  exact ⟨(isConj_iff.mpr ⟨t,he⟩).symm,open_translate (F.torus_plus ht) he ho⟩

theorem cone_open (red : G.Reductive) (x : Null G) (ho : OpenAt F (expPoint red x).val) :
    ∃ a : Coord x.property, a ≠ 0 ∧ ∀ p : Coord x.property →ₐ[K] K, p a ≠ 0 →
      ∃ b ∈ F.plus, p = b.eval.comp ((closureAction red.smooth x.property).orbitAt
        (atRep x.property)) := by
  let : Algebra.FiniteType K (Coord x.property) :=
    Algebra.FiniteType.of_surjective _ (quotient_surjective x.property)
  have htr : tr x 1 = x := Subtype.ext (localAd_one x.val)
  have hm : move (closureAction red.smooth x.property) (atRep x.property) 1 =
      atRep x.property := by
    apply AlgHom.ext
    intro a
    rw [move,AlgHom.comp_apply,orbitAt_eval,inv_one,act_one,AlgHom.id_apply]
  have hd := (paired_detects red x 1 (F := F) (by rwa [htr])).1
  rw [hm] at hd
  exact borel_orbit_open_of_detects hd

theorem cascade_fixed (red : G.Reductive) (redL : L.Reductive)
    (h : RootPosition d ι dL e w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J) (r : dL.CascadeParameters) :
    ∀ g ∈ fixed_torus F n ⊔ upperOn d J, localAd g (ι.tangent r.X) = ι.tangent r.X := by
  let y := lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩
  let Y := (G.coneAction red.smooth).stabilizer (coneEval y.val y.property)
  have hm (g : G.Point K) : g ∈ Y ↔ localAd g (ι.tangent r.X) = ι.tangent r.X :=
    mem_cone_stabilizer_iff red.smooth y.property g
  have hv (i : dL.cascade) : F.T.Weight (-(e i.val)) (ι.tangent (r.E i)) := by
    have hw := embedded_weight h.matches ((r.negative redL) i).2
    rwa [map_neg] at hw
  suffices fixed_torus F n ⊔ upperOn d J ≤ Y from fun g hg => (hm _).mp (this hg)
  apply sup_le
  · intro g hg
    apply (hm g).mpr
    rw [CascadeParameters.X,map_sum,map_sum]
    have ht := (norm_points hn hi).ge hg
    obtain ⟨t,rfl⟩ := ht
    obtain ⟨u,hu,hc⟩ := hn t
    dsimp only
    rw [hu,← map_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hw := ((h.positive _).mp (dL.recursion.subset i.property)).2
    rw [hv i,character_neg,character_mul,← hc,LinearEquiv.coe_coe,hw,
      character_neg,mul_inv_cancel,inv_one,Units.val_one,one_smul]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a,ha,q,t,rfl⟩
  apply (hm _).mpr
  rw [CascadeParameters.X,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hb,hw⟩ := (h.positive _).mp (dL.recursion.subset i.property)
  have ha' := subsystem_subset d J ha
  have hz := CReview.fixed_zero hn ha' ((hj a ha').mpr ha) hw
  exact perpendicular red ha' hb ((d.pair_zero_iff ha' hb).mpr hz) q t (hv i)

theorem cascade_scheme (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (h : RootPosition d ι dL e w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (ho : OpenAt F n) (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J)
    (r : dL.CascadeParameters) :
    let y := lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩
    IsConj n (expPoint red y).val ∧ OpenAt F (expPoint red y).val ∧
      ((G.coneAction red.smooth).schemeStabilizer (coneEval y.val y.property)).ideal.radical ⊔
        Hull.ideal F.plus = Hull.ideal (fixed_torus F n ⊔ upperOn d J) := by
  intro y
  obtain ⟨u,hu,he⟩ := match_levi red redL hι h hn hi r
  have hm : tr y u = psiPoint red ⟨n,hi⟩ := Subtype.ext he
  have he' : u * (expPoint red y).val * u⁻¹ = n := by
    rw [← expPoint_equivariant red u y]
    change (expPoint red (tr y u)).val = n
    rw [hm,expPoint_psiPoint]
  exact ⟨(isConj_iff.mpr ⟨u,he'⟩).symm,open_translate hu.1 he' ho,
    lie_scheme red hn hi ho hj y.property hu.1 he (cascade_fixed red redL h hn hi hj r)⟩

end PhaseTwo.ManuscriptOrbit
