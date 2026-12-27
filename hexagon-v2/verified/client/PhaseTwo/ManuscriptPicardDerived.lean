import PhaseTwo.ManuscriptPicardDescent
import PhaseTwo.ManuscriptGorenstein
import PhaseTwo.RepDMaps

/-!
# The simply connected cover of the derived group

The orbit in the derived group has the same normalization as the
ambient orbit. This comparison lets the descent theorem apply to any
reductive group at a lifted open normalizer representative.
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
open _root_.PhaseTwo.Manuscript.Descent

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

abbrev Der (G : AffineGroup K C) := Hull.scheme (_root_.commutator (G.Point K))
abbrev derIncl (G : AffineGroup K C) := Hull.incl (_root_.commutator (G.Point K))

variable {ρ : Y.Hom (Der G)}

theorem transport (red : G.Reductive) (x : Null G) (z : Null (Der G))
    (he : IsConj (expPoint red x).val
      ((derIncl G).point (expPoint (derived_reductive red) z).val)) :
    Nonempty (orbit_normal red x ≃+* orbit_normal (derived_reductive red) z) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp he
  let rd := derived_reductive red
  let x' := tr x g
  have he' : (derIncl G).point (expPoint rd z).val = (expPoint red x').val :=
    hg.symm.trans (expPoint_equivariant red g x).symm
  let p := ManuscriptGorenstein.quotient_by (derIncl G).pullI (ManuscriptNormal.derived red)
    (groupIdeal red x') (groupIdeal rd z)
    (ManuscriptGorenstein.cover_ideal red rd (derIncl G) (derived_center red) x' z he')
  let := group_domain red x'
  let := group_domain rd z
  obtain ⟨u,_⟩ := normalization_equiv (group_normalization red x')
  obtain ⟨v,_⟩ := normalization_equiv (group_normalization rd z)
  obtain ⟨q⟩ := ManuscriptGorenstein.integral_congr p.toRingEquiv
  let h : orbit_normal red x ≃ₐ[K] orbit_normal red x' := (model_motion red x g).equiv
  exact ⟨h.toRingEquiv.trans (u.symm.toRingEquiv.trans (q.trans v.toRingEquiv))⟩

theorem semisimple (red : G.Reductive) (hρ : SchemeCover ρ) : Semisimple Y :=
  semisimple_of_perfect hρ.reductive
    (isogeny_perfect hρ.reductive hρ.isogeny (hull_perfect red))

theorem pair_lift (red : G.Reductive) (x : Null G) (hρ : SchemeCover ρ)
    (d : F.Data) :
    ∃ (n : Y.Point K) (w : F.P ≃ₗ[ℤ] F.P), F.Implements n w.toLinearMap ∧
      n^2 = 1 ∧ OpenAt F n ∧
      IsConj (expPoint red x).val ((derIncl G).point (ρ.point n)) := by
  let rd := derived_reductive red
  obtain ⟨z,hz⟩ := ManuscriptGorenstein.lift red rd (derIncl G) (ManuscriptNormal.derived red) x
  obtain ⟨b,hb,hπ⟩ := ManuscriptNormal.lift_point hρ.reductive hρ.isogeny _
    (expPoint rd z).property
  obtain ⟨n,hc,hi,ho,w,hn,_⟩ := exists_open_normalizer hρ.reductive d b hb
  refine ⟨n,w,hn,(Chart.invol_iff _).mpr hi,ho,?_⟩
  obtain ⟨g,rfl⟩ := isConj_iff.mp hc
  exact isConj_iff.mpr ⟨(derIncl G).point (ρ.point g),by
    rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,hπ,hz]⟩

/-- The group side of Corollary 10.3. The character group is that of the
actual subgroup scheme, with its points specified over every test algebra. -/
theorem involution (red : G.Reductive) (x : Null G) (hρ : SchemeCover ρ)
    (d : F.Data) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (ho : OpenAt F n) (he : IsConj (expPoint red x).val ((derIncl G).point (ρ.point n))) :
    letI := (group_normalization red x).target
    ∃ U : Y.SubgroupEquations,
      (∀ (R : Type) [CommRing R] [Algebra K R], U.points R = minus ρ F w R) ∧
      Nonempty (ClassGroup (orbit_normal red x) ≃* Characters U.scheme) := by
  let := (group_normalization red x).target
  let rd := derived_reductive red
  let ry := hρ.reductive
  obtain ⟨y,hy⟩ := (expEquiv ry).surjective ⟨n,hi⟩
  have hy' : (expPoint ry y).val = n := congrArg Subtype.val hy
  obtain ⟨z,hz⟩ := (expEquiv rd).surjective ⟨ρ.point n,by rw [← map_pow,hi,map_one]⟩
  have hz' : (expPoint rd z).val = ρ.point n := congrArg Subtype.val hz
  obtain ⟨e⟩ := transport red x z (by rw [hz']; exact he)
  let m : Mark rd ry ρ z y F w :=
    ⟨hρ.isogeny,d,n,hn,hi,ho,by rw [hy'],by rw [hy',hz']⟩
  obtain ⟨ϕ,_⟩ := Label.descent m e (semisimple red hρ) hρ.simply (by rw [hy']; exact hn)
  exact ⟨m.equations,fun _ _ _ => rfl,⟨ϕ⟩⟩

end PhaseTwo.ManuscriptPicard
