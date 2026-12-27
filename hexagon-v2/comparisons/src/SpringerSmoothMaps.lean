import PhaseTwo.ManuscriptSpringerAll
import PhaseTwo.ManuscriptBoundDataField
import PhaseTwo.CoverProjection
import CharTwo.LocalSmoothGroup

/-!
# Smoothness and flatness needed by the geometric construction

This uses the generic correction argument of CharTwo.LocalSmoothGroup,
with the all-prime field lift. The faithfully flat criterion uses the
orbit charts of PhaseTwo.CoverProjection and reducedness of the target.
-/
noncomputable section
namespace SpringerSmoothMaps
open CharTwo CharTwo.AffineGroup CharTwo.Local.Thickening
open CharTwo.OrbitOpen
open _root_.PhaseTwo _root_.PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 100000

variable {K A B R I : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}

variable [IsAlgClosed K]

section Integral
variable [IsDomain A] (p : ℕ) [Fact p.Prime] [CharP K p]
include p

theorem generic_lift (q : R →ₐ[K] A) (hq : Function.Surjective q) (hz : Small q) :
    ∃ w : A →ₐ[K] Generic q, ∀ a, reduction q (w a) = algebraMap A (FractionRing A) a := by
  obtain ⟨w,hw⟩ := ManuscriptBound.BorelLift.field_lift p
    (fun c : K => IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos)
    (reduction_surj q hq) (reduction_small q hz) (AlgHom.id K (FractionRing A))
  exact ⟨w.comp (IsScalarTower.toAlgHom K A _),fun a => DFunLike.congr_fun hw (algebraMap A _ a)⟩

theorem good_point [Finite I] (q : MvPolynomial I K →ₐ[K] A) (hq : Function.Surjective q) :
    ∃ r ∈ good (small q), project q r ≠ 0 := by
  obtain ⟨w,hw⟩ := generic_lift p (project q) (project_onto q hq) (small q)
  obtain ⟨u,g,hg,hg'⟩ := interpolate (small q) (quotient q) w hw
  obtain ⟨t,ht,ht'⟩ := descend q (small q) g (AlgHom.id K A) hg
  refine improve (small q) u t ht' ?_
  intro x hx
  obtain ⟨x,rfl⟩ := quotient_onto q x
  rw [ht,hg',hx,map_zero,map_mul,map_sub,map_one]
  ring

theorem smooth [Algebra.FiniteType K A] (G : AffineGroup K A) : G.Smooth := by
  obtain ⟨_,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K A)
  have hg := G.translate_good G.separating_of_reduced (project q)
    (project_onto q hq) (small q) (universal q (project q) (project_onto q hq) (small q))
    (good_point p q hq)
  obtain ⟨s,hs⟩ := section_of_good (project_onto q hq) (small q) hg
  intro R S _ _ _ _ v hv hz f
  obtain ⟨g,hg⟩ := universal q v hv hz f
  exact ⟨g.comp s,AlgHom.ext fun a => (hg (s a)).trans (congrArg f (hs a))⟩

theorem smooth_connected [Algebra.FiniteType K A] (G : AffineGroup K A) : SmoothConnected G :=
  ⟨smooth p G,G.separating_of_reduced.geometric⟩

end Integral

theorem faithful [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsDomain B]
    (sep : G.separating) (hs : Function.Surjective (π.point (R := K))) :
    FaithfullyFlat π.pull.toRingHom := by
  have hi : Function.Injective π.pull := by
    intro a b h
    apply sep
    intro g
    obtain ⟨x,rfl⟩ := hs g
    exact congrArg x.eval h
  have hc : Covers π.pull (charts π.pull) := by
    rw [←Residual.map_as_orbit]
    exact orbit_cover_domain _ _ (by rw [Residual.map_as_orbit]; exact hi)
  have h : Covers (AlgHom.id K A) (charts π.pull) := by
    apply covers_of_points
    intro a
    obtain ⟨x,hx⟩ := hs ⟨a⟩
    have he : x.eval.comp π.pull = a := congrArg Point.eval hx
    have h' := hc.comp x.eval
    rw [he] at h'
    by_contra! hz
    have hk : Ideal.span (a '' charts π.pull) ≤ ⊥ := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨s,hg,rfl⟩
      exact hz s hg
    rw [show Ideal.span (a '' charts π.pull) = ⊤ from h'] at hk
    exact top_ne_bot (le_bot_iff.mp hk)
  let := π.pull.toAlgebra
  refine ⟨flat_of_cover hc,?_⟩
  intro M _ _
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact h.vanish x fun s ht => chart_pure ht.2 ((map_ne_zero_iff _ hi).mpr ht.1) x hx

#print axioms smooth_connected
#print axioms faithful

end SpringerSmoothMaps
