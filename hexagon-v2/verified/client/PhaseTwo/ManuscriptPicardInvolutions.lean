import PhaseTwo.ManuscriptPicardDerived
import PhaseTwo.ManuscriptOrbitJetLongest

/-!
# The Picard group of the entire involution variety

The cascade supplies the open representative. Its image downstairs
is dense as well. Normality identifies the original coordinate ring
with the normalization and the central subgroup becomes the whole
two-torsion of the kernel, over every test algebra.
-/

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

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}
    {ρ : Y.Hom (Der G)}

omit [CharP K 2] [IsAlgClosed K] in
theorem integral [IsDomain R] [IsIntegrallyClosed R] :
    Nonempty (R ≃+* integralClosure R (FractionRing R)) := by
  let f := algebraMap R (integralClosure R (FractionRing R))
  refine ⟨RingEquiv.ofBijective f ⟨fun a b he => IsFractionRing.injective R (FractionRing R)
    (congrArg Subtype.val he),fun u => ?_⟩⟩
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp u.property
  exact ⟨a,Subtype.ext ha⟩

theorem dense_down (red : G.Reductive) (ry : Y.Reductive) (hπ : CentralIsogeny π)
    (x : Null G) (y : Null Y) (he : π.point (expPoint ry y).val = (expPoint red x).val)
    (hd : Function.Injective (groupPull ry y)) :
    Nonempty (G.Involutions ≃+* orbit_normal red x) := by
  have hg : (π.point (R := K)).range ⊔ Subgroup.center (G.Point K) = ⊤ := by
    rw [MonoidHom.range_eq_top.mpr hπ.point_surjective,top_sup_eq]
  have hb : Function.Bijective (groupRes red x) := by
    refine ⟨?_,(group_model red x).onto⟩
    rw [injective_iff_map_eq_zero]
    intro b hb
    have h : b ∈ groupIdeal red x := (groupRes_zero red x b).mp hb
    have h' : groupPull ry y (π.pullI b) = 0 :=
      (ManuscriptGorenstein.cover_ideal red ry π hg x y he b).mpr h
    exact ManuscriptNormal.pull_injective ry hπ
      ((hd (h'.trans (map_zero _).symm)).trans (map_zero _).symm)
  let := (paired_domains red).2
  let := ManuscriptNormal.involutions red
  let := group_domain red x
  obtain ⟨u⟩ := integral (R := G.Involutions)
  obtain ⟨q⟩ := ManuscriptGorenstein.integral_congr (AlgEquiv.ofBijective _ hb).toRingEquiv
  obtain ⟨v,_⟩ := normalization_equiv (group_normalization red x)
  exact ⟨u.trans (q.trans v.toRingEquiv)⟩

omit [Algebra.FiniteType K C] in
theorem kernel_two (ry : Y.Reductive) (hs : Semisimple Y)
    (hc : SimplyConnected Y) (hπ : CentralIsogeny π) (d : F.Data)
    (p : d.Representative) {z : Y.Point R} (hz : π.point z = 1) (hi : z^2 = 1) :
    z ∈ minus π F d.w₀ R := by
  let := ry.domain
  obtain ⟨r,hd⟩ := root_structure K Y ry F d
  have h : z ∈ SchemeCenter.points Y R := by
    intro S _ _ e
    apply hπ.central
    change Point.extend e (π.point z) = _
    rw [hz,map_one]
  exact ⟨hz,ManuscriptOrbit.central_in_image hs hc ((r.spaces hd).opposition r.central) p h hi⟩

theorem full (red : G.Reductive) (hρ : SchemeCover ρ) (d : F.Data) :
    letI := (paired_domains red).2
    ∃ U : Y.SubgroupEquations,
      (∀ (R : Type) [CommRing R] [Algebra K R] (z : Y.Point R),
        z ∈ U.points R ↔ ρ.point z = 1 ∧ z^2 = 1) ∧
      Nonempty (ClassGroup G.Involutions ≃* Characters U.scheme) := by
  let := (paired_domains red).2
  let rd := derived_reductive red
  let ry := hρ.reductive
  obtain ⟨r⟩ := d.cascadeParameters_exist ry
  obtain ⟨hi,_,o,_⟩ := r.manuscript ry
  let p : d.Representative :=
    ⟨r.n,inv_eq_iff_mul_eq_one.mpr (by rw [← sq,hi]),
      (r.formulas ry).opposite,(r.formulas ry).representative⟩
  have hn := cascade_implements ry r
  have ho := ManuscriptOrbit.open_longest ry hn hi
  obtain ⟨y,hy⟩ := (expEquiv ry).surjective ⟨r.n,hi⟩
  have hy' : (expPoint ry y).val = r.n := congrArg Subtype.val hy
  have hh : Function.Injective (groupPull ry y) := by
    change Function.Injective ((Y.involutionAction ry.smooth).orbitAt
      (involutionEval (expPoint ry y).val (expPoint ry y).property))
    rw [show expPoint ry y = ⟨r.n,hi⟩ from hy]
    exact o.group.detects.injective
  obtain ⟨z,hz⟩ := (expEquiv rd).surjective ⟨ρ.point r.n,by rw [← map_pow,hi,map_one]⟩
  have hz' : (expPoint rd z).val = ρ.point r.n := congrArg Subtype.val hz
  have he : ρ.point (expPoint ry y).val = (expPoint rd z).val := by rw [hy',hz']
  obtain ⟨e₀⟩ := dense_down rd ry hρ.isogeny z y he hh
  let e := (AlgEquiv.ofBijective _ (ManuscriptNormal.derived red)).toRingEquiv.trans e₀
  let m : Mark rd ry ρ z y F d.w₀ := ⟨hρ.isogeny,d,r.n,hn,hi,ho,by rw [hy'],he⟩
  have hs := semisimple red hρ
  obtain ⟨ϕ,_⟩ := Label.descent m e hs hρ.simply (by rw [hy']; exact hn)
  refine ⟨m.equations,fun R _ _ t => ?_,⟨ϕ⟩⟩
  change t ∈ minus ρ F d.w₀ R ↔ _
  refine ⟨fun ht => ⟨ht.1,?_⟩,fun ht => kernel_two ry hs hρ.simply hρ.isogeny d p ht.1 ht.2⟩
  simpa only [mul_one] using (m.translate ht (OnClosure.one ry y)).square

end PhaseTwo.ManuscriptPicard
