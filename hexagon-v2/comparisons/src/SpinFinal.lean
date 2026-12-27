import SpinDirectSource
import SpinCanonical
import SpinAllRanks
import SpinCorollary
import PhaseTwo.DerivedCoverTransport
import PhaseTwo.DerivedCoverSemisimple

/-!
# Uniform Clifford comparison for every dimension in Corollary 12.4
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford CharTwo.OrbitOpen
attribute [local instance] special_finite tensor_finiteType
variable [CharP K 2] [IsAlgClosed K]

open DerivedCover
open PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (symplectic_source)
attribute [local instance] finite Sp.finite
variable (K) (hn : 0 < n) (he : alt = true → 2 ≤ n)

include hn he in
/-- Dimension three follows by transporting the released Sp₂ model across
the two identifications of the very same Clifford functor. -/
theorem all_source : Semisimple (group K n alt) ∧ SimplyConnected (group K n alt) := by
  by_cases h : 2 ≤ n
  · exact source K alt h
  have hv : alt = false := by cases alt <;> simp_all
  have hu : n = 1 := by omega
  subst alt n
  obtain ⟨i⟩ := three_clifford K
  let j := comparison K hn he
  obtain ⟨hs,hc⟩ := symplectic_source K 1
  have hr := reductive K hn he
  have hs' := (semisimple_isogeny_iff hr hs.reductive (three_cover K).isogeny).mp hs
  obtain ⟨hp,hy⟩ := isogeny K hn he
  exact ⟨(semisimple_isogeny_iff hr hy hp).mpr hs',hc.iso (i.compare j)⟩

include hn he in
/-- No source, flag, root labelling, or vector representation is supplied. -/
theorem geometry : Geometry (π K n alt) :=
  (comparison K hn he).geometry (all_source K hn he).1 (all_source K hn he).2
    (isogeny K hn he).1 (reductive K hn he) (full K n alt)

include hn he in
/-- Coordinates of the Clifford functor, the unique map determined by
conjugation, and the full scheme preimages in the represented nullcone. -/
theorem complete :
    ∃ Q : (spinFunctor K n alt).Coordinates (ring K n alt), Q.groupScheme = group K n alt ∧
      ∃! p : Q.groupScheme.Hom (special K n alt),
        Conjugation Q p ∧ Geometry p ∧
        ∀ (T : Type) [CommRing T] [Algebra K T] (x : Q.groupScheme.Point T),
          p.point x = 1 ↔ ∃ r : T, r^2 = 1 ∧
            (readSpin Q x).val = algebraMap T (algebra n alt T) r := by
  let q := comparison K hn he
  exact ⟨_,q.recovered,_,⟨q.conjugates,q.property (fun _ p => Geometry p) (geometry K hn he),
    fun _ _ _ x => q.represented_kernel x⟩,fun _ h => Conjugation.unique h.1 q.conjugates⟩

theorem matrix_criterion (g : End n alt R) :
    (∃ x : (special K n alt).Point R, toMatrix x = g) ↔ SpecialTest K g := by
  constructor
  · rintro ⟨x,rfl⟩
    exact special_test x
  intro hg
  let := SpinComparison.finite K n alt
  obtain ⟨y,rfl⟩ := (matrix_range (K := K) g).mpr hg.1
  have sep := (ambient K n alt).separating_of_smooth (smooth K n alt)
  obtain ⟨b,hb⟩ := neutral_cut sep
  rw [neutral_component sep] at hb
  suffices InSubgroup (component (ambient K n alt)) y by
    obtain ⟨x,rfl⟩ := (Hull.points _ _).mpr this
    exact ⟨x,rfl⟩
  rw [hb.test]
  obtain ⟨p,rfl⟩ := (Ideal.Quotient.mkₐ_surjective K (ideal K n alt)) b
  have hp := hg.2 p ((domains_iff p).mp (fun T _ _ _ z => by rw [← map_pow,hb.idem]))
  rw [← map_one (matrix (K := K) (n := n) (alt := alt) (R := R)),
    ← quotient_eval,← quotient_eval,AlgHom.comp_apply,AlgHom.comp_apply,Point.one_eval,hb.counit,map_zero] at hp
  exact hp

include hn he in
theorem local_lift (g : End n alt R) (hg : SpecialTest K g) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (u : R →ₐ[K] T), Fppf u.toRingHom ∧
      ∃ z : Spin n alt T, ∀ v : Space n alt T,
        z.val * ι v * reversal z.val = ι ((g.map u).mulVec v) := by
  obtain ⟨x,rfl⟩ := (matrix_criterion K _).mpr hg
  obtain ⟨T,_,_,u,hu,z,hz⟩ := lift K hn he x
  exact ⟨T,_,_,u,hu,z,fun v => by rw [(comparison K hn he).vector_action,hz,toMatrix_extend]⟩

variable [Algebra.FiniteType K A] {red : G.Reductive} {V : Small.Family G n alt}
    {a : Axis (projection red V)}

/-- Specialize to any of the five released families via complete_B, complete_D,
complete_three, complete_four, complete_five. Both axes and the actual ideals match. -/
theorem release_iso (h : Matched red V a) :
    ∃ i : G.Isomorphism (group K n alt),
      (π K n alt).comp i.hom = projection red V ∧
      (∀ (T : Type) [CommRing T] [Algebra K T] (r : T) (hr : r^2 = 1),
        i.hom.point (a.point r hr) = (axis K hn he).point r hr) ∧
      ∀ r, Ideal.map i.hom.pullN (Ideal.map (π K n alt).pullN (rankIdeal K n r alt)) =
        Small.preimageIdeal red V r := by
  obtain ⟨e,_⟩ := h.clifford
  let j := comparison K hn he
  exact ⟨e.compare j,e.change_action j,fun _ _ _ _ hr => e.change_axis j hr,
    fun r => (e.change_ideal j r).trans (h.exact_ideal r)⟩

#print axioms all_source
#print axioms geometry
#print axioms complete
#print axioms matrix_criterion
#print axioms local_lift
#print axioms release_iso

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
