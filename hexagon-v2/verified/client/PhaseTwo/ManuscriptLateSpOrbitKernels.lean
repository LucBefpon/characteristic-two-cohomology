import PhaseTwo.ManuscriptLateSpOrbitAlternating
import PhaseTwo.ManuscriptLateSpOrbitFixed

/-! # Corollary 12.4, comparison with the paired orbit rings -/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Minors (gram RankRing frameMap witness Family)
open Pf (select Rect ordinary)
variable {r : ℕ}
open PhaseTwo.Orbit PhaseTwo.Multiplicity
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
attribute [local instance] finite
variable [CharP K 2] [IsAlgClosed K]
open Pf (pointP alternating AltRing Alternating)
attribute [local instance] Pf.alt_domain Pf.alt_char

theorem alt_orbit_kernel {x : Null (group K n)} (hx : Realizes x (pointP (origin n r K))) :
    RingHom.ker (orbitMap x) = RingHom.ker (Pf.altMap K n r) := by
  apply le_antisymm
  · intro b hb
    have he := alt_generic_zero hx ((orbit_zero x b).mp hb)
    change Pf.altMap K n r b = 0
    apply Pf.altFrame_inj K n r
    rw [map_zero,← AlgHom.comp_apply,Pf.altMap,evalMatrix_comp,Pf.altFrame_image]
    exact he
  have h : Pf.rawAlternating K n r ≤ RingHom.ker (orbitMap x) := by
    intro b hb
    apply (orbit_zero x b).mpr
    apply (group K n).separating_of_smooth (reductive K n).smooth
    intro g
    have he := orbitPull_test hx g
    rw [altOrigin_map] at he
    rw [map_zero,← AlgHom.comp_apply,he]
    obtain ⟨ha,hz,hr⟩ := altOrigin_facts K n r
    obtain ⟨hc,hd⟩ := move_alt ha hz (points K n K g)
    exact ((Pf.raw_test K _).mpr (by
      rw [Symplectic.value,variableMatrix_eval]
      exact ⟨hc,hd,cut_congruence _ _ hr⟩)) hb
  let := group_domain (reductive K n) x
  change RingHom.ker (Pf.altMap K n r).toRingHom ≤ _
  rw [Pf.altMap_kernel]
  rintro b ⟨j,hj⟩
  exact IsNilpotent.eq_zero (show IsNilpotent (orbitMap x b) from
    ⟨j,by rw [← map_pow]; exact h hj⟩)

theorem alt_orbit (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n r : ℕ) :
    ∃ (x : Null (group K n)) (e : AltRing K n r ≃ₐ[K] GroupCoord (reductive K n) x),
      (alternating K n r).map e = orbitZ x := by
  obtain ⟨ha,hz,_⟩ := altOrigin_facts K n r
  obtain ⟨x,hx⟩ := realizes_matrix (Z := pointP (origin n r K)) (Matrix.ext fun _ _ => ha.symm _ _) hz
  obtain ⟨e,he⟩ := presented_iso _ (Pf.altMap_surjective K n r) _ (orbitMap_onto x)
    (alt_orbit_kernel hx).symm
  refine ⟨x,e,Matrix.ext fun i j => ?_⟩
  have h := DFunLike.congr_fun he (MvPolynomial.X (i,j))
  rw [AlgHom.comp_apply,Pf.altMap,evalMatrix_X] at h
  exact h

theorem ordinary_orbit (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n r : ℕ) :
    ∃ (x : Null (group K n)) (e : RankRing K n r ≃ₐ[K] GroupCoord (reductive K n) x),
      (ordinary K n r).map e = orbitZ x := by
  obtain ⟨x,hx⟩ := realizes_matrix (Minors.gram_transpose _ _) (origin_square n r K)
  have h : RingHom.ker (Minors.proj K n r) = RingHom.ker (orbitMap x) := by
    rw [orbit_kernel hx]
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨e,he⟩ := presented_iso _ (Ideal.Quotient.mkₐ_surjective K _) _ (orbitMap_onto x) h
  exact ⟨x,e,Matrix.ext fun i j => DFunLike.congr_fun he (MvPolynomial.X (i,j))⟩

end
end PhaseTwo.ManuscriptLate.Sp
