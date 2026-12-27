import PhaseTwo.ManuscriptLateSmallScheme

/-! # Corollary 12.4, the Spin₅ preimage of the rank-one locus -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}
open CharTwo.AstraSprint.Lines CharTwo.PhaseTwo.AC
open PhaseTwo.Rep PhaseTwo.DerivedCover
open CharTwo.Extension.Rigidity CharTwo.Vertex
attribute [local instance] tensor_finiteType Sp.finite
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
attribute [local instance] Pf.alt_domain Pf.alt_char
variable (K)

theorem orbit_realization (p : (spin₅ K).Cone →ₐ[K] K)
    (hp : (Sp.coneZ K 2).map p = Pf.pointP (Sp.origin 2 2 K)) :
    I₅ K = Orbit.ideal ((spin₅ K).coneAction (Sp.smooth K 2)) p := by
  obtain ⟨ha,hz,_⟩ := Sp.altOrigin_facts K 2 2
  obtain ⟨x,hx⟩ := Sp.realizes_matrix ha.transpose hz
  let X := (spin₅ K).coneAction (Sp.smooth K 2)
  let u := evalMatrix (K := K) (Sp.coneZ K 2)
  have hu : Function.Surjective u := by
    intro a
    obtain ⟨b,rfl⟩ := (Sp.coneIso K 2).surjective a
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Minors.rankIdeal K 2 2) b
    exact ⟨f,rfl⟩
  have hh : (X.orbitAt p).comp u = Sp.orbitPull x := by
    apply AlgHom.ext
    intro f
    apply (spin₅ K).separating_of_smooth (Sp.smooth K 2)
    intro g
    rw [← AlgHom.comp_apply,← AlgHom.comp_apply,Sp.orbitPull_test hx,Sp.altOrigin_map,
      ← AlgHom.comp_assoc,AlgebraAction.orbitAt_comp]
    have he : (Algebra.ofId K K).comp p = p := by
      ext z
      rw [AlgHom.comp_apply,Algebra.ofId_apply,Algebra.algebraMap_self_apply]
    rw [he,show u = evalMatrix (Sp.coneZ K 2) from rfl,evalMatrix_comp]
    change evalMatrix (K := K) ((Sp.coneZ K 2).map
      (((Sp.group K 2).coneAction (Sp.smooth K 2)).point p g⁻¹)) f = _
    rw [Sp.coneZ_point,hp]
  have h := Pf.alt_facts K 2 2
  obtain ⟨q,hq⟩ := Z_exists K _ h.alt.transpose h.mat
  have hq' : q.comp u = Pf.altMap K 2 2 := by
    rw [show u = evalMatrix (Sp.coneZ K 2) from rfl,evalMatrix_comp,hq]
    rfl
  rw [show I₅ K = RingHom.ker q from le_antisymm (factor K q hq) (factors_back K q hq)]
  ext z
  obtain ⟨f,rfl⟩ := hu z
  change q (u f) = 0 ↔ X.orbitAt p (u f) = 0
  rw [← AlgHom.comp_apply,← AlgHom.comp_apply,hq',hh,← Sp.orbit_zero]
  exact (congrArg (fun J : Ideal (MatPoly (Letter 2) K) => f ∈ J)
    (Sp.alt_orbit_kernel hx).symm).to_iff

theorem preimage₅_one : Result (Sp.reductive K 2) (I₅ K) := by
  have h := Pf.alt_facts K 2 2
  obtain ⟨q,hq⟩ := Z_exists K _ h.alt.transpose h.mat
  have hq' : Function.Surjective q := by
    intro b
    obtain ⟨a,rfl⟩ := Pf.altMap_surjective K 2 2 b
    refine ⟨evalMatrix (K := K) (Sp.coneZ K 2) a,?_⟩
    rw [← AlgHom.comp_apply,evalMatrix_comp,hq]
    rfl
  have hk : RingHom.ker (Ideal.Quotient.mkₐ K (I₅ K)) = RingHom.ker q := by
    rw [← show I₅ K = RingHom.ker q from le_antisymm (factor K q hq) (factors_back K q hq)]
    ext z
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨e,_⟩ := Sp.presented_iso _ (Ideal.Quotient.mkₐ_surjective K _) q hq' hk
  obtain ⟨hn,hg,_⟩ := Sp.pfaffian_singularities K 2 2 true
  obtain ⟨ha,hz,_⟩ := Sp.altOrigin_facts K 2 2
  obtain ⟨p,hp⟩ := Z_exists K _ ha.transpose hz
  refine ⟨IsIntegrallyClosed.of_equiv e.symm.toRingEquiv,gorenstein_equiv e.toRingEquiv hg,
    lieOfConePoint p,?_⟩
  rw [coneEval_lieOfConePoint]
  exact orbit_realization K p hp

theorem preimage₅ {r : ℕ} (hr : 1 ≤ r) (hn : r ≤ 2) :
    Result (Sp.reductive K 2) (preideal (spin₅ K) r (vector₅ K)) := by
  rcases show r = 1 ∨ r = 2 by omega with rfl|rfl
  · exact preimage₅_one K
  exact preimage₅_top K

end
end PhaseTwo.ManuscriptLate.Small
