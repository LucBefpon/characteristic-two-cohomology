import PhaseTwo.ManuscriptLateConeKernel
import PhaseTwo.RepJointDegree
import CharTwo.Contraction
import CharTwo.VertexSymmetricPolynomial

/-! # Corollary on translations, infinitesimal stability of the reduced nullcone

Contraction along a vector of the central Lie kernel agrees on the
dense orbit with differentiation along that orbit. It therefore
preserves the radical of the restricted-square equations.
-/
namespace PhaseTwo.ManuscriptLate.ConeDescent
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction MvPolynomial
open PhaseTwo.DerivedCover PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CharP K 2] [Algebra.FiniteType K A]
  {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}

theorem on_linear (z : L.lie) (f : Module.Dual K L.lie) :
    L.contract z (L.model.linear f) = algebraMap K L.Q (f z) := by
  obtain ⟨a,rfl⟩ := L.jetCovector_surjective f
  exact LinearMap.congr_fun (L.contract_linear z) a

theorem contract_orbit (s : L.Smooth) {x : L.lie} (hx : L.rsq x = 0) (v : L.lie) (p : L.Q) :
    coneEval x hx (L.polyD.restrict (L.contract (L.model.ad x v) p)) =
      (L.coneAction s).orbitDifferential (coneEval x hx) v (L.polyD.restrict p) := by
  have h (a : A) : coneEval x hx (L.polyD.restrict
      (L.contract (L.model.ad x v) (L.linearJet a))) =
      (L.coneAction s).orbitDifferential (coneEval x hx) v (L.polyD.restrict (L.linearJet a)) := by
    rw [coneDifferential_linear,L.linearJet_apply,on_linear,AlgHom.commutes,AlgHom.commutes]
    rfl
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap,Derivation.map_algebraMap,map_zero,map_zero,AlgHom.commutes]
    change 0 = coneEval x hx (((L.coneAction s).deriv v) (algebraMap K L.Cone c))
    rw [Derivation.map_algebraMap,map_zero]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_add,
      map_mul,map_mul,hp,← L.linearJet_coordLift,h,map_mul,orbitDifferential_mul]

variable [IsAlgClosed K]

theorem contract_stable (hs : Semisimple L) (hc : SimplyConnected L)
    (hπ : CentralIsogeny π) {z : L.lie} (hz : π.tangent z = 0) {p : L.Q}
    (hp : L.polyD.restrict p = 0) : L.polyD.restrict (L.contract z p) = 0 := by
  let red := hs.reductive
  obtain ⟨F⟩ := flag_existence K L red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨_,hx,horb,_⟩ := r.manuscript red
  obtain ⟨v,hv⟩ := tangent_at_cascade hs hc hπ hz r
  apply orbit_separates red.smooth horb.lie.locus_embedding
  intro g
  have hy : L.rsq (localAd g r.X) = 0 := by rw [localAd_sq,hx,map_zero]
  have he : L.model.ad (localAd g r.X) (localAd g v) = z := by
    rw [localAd_ad,hv,hπ.tangent_ker_localAd hz]
  rw [orbitAt_eval,← AlgHom.comp_apply,← coneEval_translate red.smooth _ hx g hy rfl,
    ← he,contract_orbit red.smooth hy,hp,map_zero]

end
end PhaseTwo.ManuscriptLate.ConeDescent
