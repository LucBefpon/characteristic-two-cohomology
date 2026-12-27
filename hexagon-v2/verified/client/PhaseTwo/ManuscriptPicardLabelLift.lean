import PhaseTwo.ManuscriptPicardLabelOpen

/-!
# Corollary 10.3, lifting the prescribed open normalizer

Any two involutive representatives of the same normalizer action are
torus conjugate. Lift this last conjugation modulo the ambient center.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Labels

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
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

open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
variable {y : G.Point K} {w : H.P ≃ₗ[ℤ] H.P} {j : H.P →ₗ[ℤ] F.P}

theorem Aligned.lift (h : Aligned ρ F H) (red : G.Reductive) (hρ : SchemeCover ρ)
    (d : H.Data) (q : F.Data) (x : Null G)
    (hc : IsConj (expPoint red x).val y) (hy : H.Implements y w.toLinearMap)
    (ho : OpenAt H y) :
    ∃ (m : Y.Point K) (v : F.P ≃ₗ[ℤ] F.P),
      (project ρ).point m = y ∧ F.Implements m v.toLinearMap ∧ m^2 = 1 ∧ OpenAt F m := by
  obtain ⟨n,u,hn,hi,hn',hc'⟩ := pair_lift red x hρ q
  have he : OpenCell H (expPoint red x).val y := by
    refine ⟨1,H.plus.one_mem,1,H.plus.one_mem,?_⟩
    rw [one_mul,mul_one]
    exact ⟨hc,ho⟩
  have hp := (h.label red hρ d hn hn' hc' hy he).1
  have hi' : ((project ρ).point n)^2 = 1 := by rw [← map_pow,hi,map_one]
  have hy' : y^2 = 1 := by
    obtain ⟨g,hg⟩ := isConj_iff.mp hc
    rw [← hg,conj_pow,(expPoint red x).property,mul_one,mul_inv_cancel]
  obtain ⟨t,ht,ht'⟩ := conjugate_lifts_by_torus red d hy hp
    ((Chart.invol_iff _).mp hy') ((Chart.invol_iff _).mp hi')
  obtain ⟨a,z,hz,haz⟩ := split red hρ t
  have ha : a ∈ F.T.τ.range := (h.torus a).mpr
    ((H.T.τ.range.mul_mem_cancel_right (center_le_torus red H.T H.maximal hz)).mp
      (haz.symm ▸ ht))
  let m := a*n*a⁻¹
  have hm : (project ρ).point m = y := (project_conj hz haz n).trans ht'
  have hv (s : Y.Point K) : s ∈ F.T.τ.range ↔ m⁻¹*s*m ∈ F.T.τ.range := by
    rw [h.torus,h.torus,map_mul,map_mul,map_inv,hm]
    exact normalize_torus hy _
  obtain ⟨v,hv,_⟩ := F.normalizer_action hv
  have hu : UpperConj F n m := ⟨a,F.torus_plus ha,rfl⟩
  exact ⟨m,v,hm,hv,by unfold m; rw [conj_pow,hi,mul_one,mul_inv_cancel],hu.openAt hn'⟩


end PhaseTwo.ManuscriptPicard.Labels
