import PhaseTwo.RepJetOpen
import PhaseTwo.RepRootChart
import ExtensionA204.FaceAndDoubleRees

/-!
# Extending the lifting property to every ray of the residual cone
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup CharTwo.Local CharTwo.ExtensionA204.FaceAndDoubleRees
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {G : AffineGroup K A}
open Polynomial

theorem cone_meets_ray (x : G.lie) (hx : G.rsq x = 0)
    {a : G.Cone} (ha : coneEval 0 G.local_rsq_zero a ≠ 0) :
    ∃ t : Kˣ, coneEval ((t : K) • x) (rsq_smul_zero G _ hx) a ≠ 0 := by
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective a
  let q := MvPolynomial.aeval (R := K) (fun i => X * C (G.lieBasis.coord i x))
  have he (t : K) : (q p).eval t = coneEval (t • x) (rsq_smul_zero G _ hx)
      (G.polyD.restrict p) := by
    have he' : (Polynomial.aeval t).comp q = atVec G.lieBasis (t • x) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,atVec_X,map_smul,smul_eq_mul]
      simp only [q,MvPolynomial.aeval_X,map_mul,aeval_X,aeval_C,Algebra.algebraMap_self_apply]
    change _ = atVec G.lieBasis (t • x) p
    rw [← he',AlgHom.comp_apply,Polynomial.coe_aeval_eq_eval]
  by_contra! hn
  have hz : q p = 0 := poly_units_ext fun t => by rw [he,hn,eval_zero]
  have he' := he 0
  change eval 0 (q p) = atVec G.lieBasis (0 • x) p at he'
  rw [zero_smul,hz,eval_zero] at he'
  exact ha he'.symm

theorem jet_axis [Algebra.FiniteType K R] {n : ℕ} {ψ : R →ₐ[K] coneProd G n}
    (hj : JetAt ψ (coneProdOrigin G)) (x : G.lie) (hx : G.rsq x = 0) :
    ∃ t : Kˣ, JetAt ψ (origin (coneEval ((t : K) • x) (rsq_smul_zero G _ hx)) n) := by
  let := coneProd_finite (n := n) G
  obtain ⟨a,ha,hv⟩ := jet_open hj
  let b := MvPolynomial.aeval (R := G.Cone) (0 : Fin n → G.Cone) a
  have hb : coneEval 0 G.local_rsq_zero b ≠ 0 := by
    change coneProdOrigin G a ≠ 0
    rw [ha]
    exact one_ne_zero
  obtain ⟨t,ht⟩ := cone_meets_ray x hx hb
  exact ⟨t,hv _ ht⟩


end PhaseTwo.Rep
