import PhaseTwo.ManuscriptLinePaired
import PhaseTwo.DerivedCover
import PhaseTwo.RepOrder

/-!
# Corollary 10.3, the two maximal tori

For a prescribed flag of the ambient group, the maximal torus of a
given simply connected cover above it is the full inverse image on
geometric points. Every conjugator lifts up to a central factor.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Labels

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.PhaseTwo.AC
open CharTwo.Lattice CharTwo.AstraSprint.Orbit CharTwo.Extension.Integration
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Derived _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 180000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Y : AffineGroup K A} {G : AffineGroup K C} {ρ : Y.Hom (Der G)}
    {F : Y.Flag} {H : G.Flag} {d : H.Data}


abbrev project (ρ : Y.Hom (Der G)) := (derIncl G).comp ρ

theorem split (red : G.Reductive) (hρ : SchemeCover ρ) (g : G.Point K) :
    ∃ y : Y.Point K, ∃ z ∈ Subgroup.center (G.Point K), (project ρ).point y * z = g := by
  obtain ⟨_,⟨a,rfl⟩,z,hz,he⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ ((derIncl G).point (R := K)).range ⊔ Subgroup.center (G.Point K) by
      rw [derived_center red]; exact Subgroup.mem_top _)
  obtain ⟨y,rfl⟩ := hρ.isogeny.point_surjective a
  exact ⟨y,z,hz,he⟩

theorem preimage (red : G.Reductive) (hρ : SchemeCover ρ) (b : Based d ρ)
    (y : Y.Point K) :
    y ∈ b.T.τ.range ↔ (project ρ).point y ∈ H.T.τ.range := by
  constructor
  · rintro ⟨t,rfl⟩
    have he := b.over t
    rw [scTorusMap,MonoidHom.comp_apply,H.T.splitMap_ground] at he
    exact ⟨_,he.symm⟩
  intro hy
  have hi : (project ρ).point y ∈ (scTorusMap d K).range := by
    rw [← derived_torus red d]
    exact ⟨⟨ρ.point y,rfl⟩,hy⟩
  obtain ⟨z,hz⟩ := hi
  have h : ρ.point (b.coroot K z) = ρ.point y :=
    Hull.point_inj _ ((b.coroot_over z).trans hz)
  have ht : b.coroot K z ∈ b.T.τ.range := by
    rw [← b.T.splitMap_ground,← b.coroot_range K]
    exact ⟨z,rfl⟩
  have hc : y * (b.coroot K z)⁻¹ ∈ Subgroup.center (Y.Point K) :=
    hρ.isogeny.central K _ (by rw [map_mul,map_inv,h,mul_inv_cancel])
  simpa only [inv_mul_cancel_right] using
    b.T.τ.range.mul_mem (center_le_torus hρ.reductive b.T b.maximal hc) ht

theorem split_torus (red : G.Reductive) (hρ : SchemeCover ρ) (b : Based d ρ)
    {g : G.Point K} (hg : g ∈ H.T.τ.range) :
    ∃ y ∈ b.T.τ.range, ∃ z ∈ Subgroup.center (G.Point K), (project ρ).point y * z = g := by
  obtain ⟨y,z,hz,rfl⟩ := split red hρ g
  refine ⟨y,(preimage red hρ b y).mpr ?_,z,hz,rfl⟩
  simpa only [mul_inv_cancel_right] using
    H.T.τ.range.mul_mem hg (H.T.τ.range.inv_mem (center_le_torus red H.T H.maximal hz))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C] in
theorem project_conj {a : Y.Point K} {z g : G.Point K}
    (hz : z ∈ Subgroup.center (G.Point K)) (he : (project ρ).point a * z = g) (x : Y.Point K) :
    (project ρ).point (a*x*a⁻¹) = g * (project ρ).point x * g⁻¹ := by
  subst g
  rw [map_mul,map_mul,map_inv,mul_inv_rev,mul_assoc _ z,
    ← Subgroup.mem_center_iff.mp hz ((project ρ).point x),← mul_assoc,
    ← mul_assoc _ _ z,mul_inv_cancel_right]


end PhaseTwo.ManuscriptPicard.Labels
