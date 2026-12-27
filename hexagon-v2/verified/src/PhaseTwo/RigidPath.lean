import PhaseTwo.RigidWeights
import CharTwo.GeoFamily
import CharTwo.CascadeVector

/-!
# Integrating the residual negative tangent

If v has only Γ-weights of cascade degree at most −2, multiply root paths
with velocities its weight components. On a vector of Γ-weight degree at most
−2 all terms of order ≥ 2 have weight below −4 and therefore vanish.
In particular, when [X,v]=0 the entire path stabilizes X. This last step is
needed because the ordinary scheme centralizer may have infinitesimal directions.
-/

namespace PhaseTwo.Rigid

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open CharTwo.Extension.RootWeights CharTwo.Geometric
open Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {v : G.lie} {m : ℕ} {μ ν : F.P}

theorem parameter_linear (red : G.Reductive) (p : F.Parameter μ)
    (hg : μ ∈ d.Γ) (hd : d.degree μ ≤ -2) (hν : ν ∈ d.Γ) (hn : d.degree ν ≤ -2)
    {x : G.lie} (hx : F.T.Weight ν x) (t : K) :
    localAd (p.u t) x = x + t • G.model.ad x p.vector := by
  obtain ⟨hs,he⟩ := d.index_geometry red
  have hhi (i : ℕ) (hi : 1 < i) : p.term x i = 0 := by
    refine weight_zero_of_lt_neg4 d he hs
      (d.Γ.add_mem hν (d.Γ.smul_mem (i : ℤ) hg)) ?_ (p.term_weight hx i)
    rw [d.degree_add,show d.degree ((i : ℤ) • μ) = (i : ℤ) * d.degree μ from smul_pair _ _ _]
    have hl := mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg i)
    omega
  rw [Extension.FixedVector.parameter_expansion_exact p x 1 hhi t,
    Finset.sum_range_succ,Finset.sum_range_one,pow_zero,one_smul,p.term_zero,pow_one,p.term_one]

/-- The path has linear action on negative weights and trivial action in degree ≤ −4. -/
def Integrates (d : F.Data) (v : G.lie) : Prop :=
  ∃ c : G.Point K[X], Point.specializeAt 0 c = 1 ∧ c.pathTerm 1 = v.val ∧
    ∀ ν ∈ d.Γ, ∀ x : G.lie, F.T.Weight ν x → ∀ t : K,
      (d.degree ν ≤ -2 → localAd (Point.specializeAt t c) x = x + t • G.model.ad x v) ∧
      (d.degree ν ≤ -4 → localAd (Point.specializeAt t c) x = x)

omit [IsAlgClosed K] in
theorem integrates_zero (d : F.Data) : Integrates d 0 := by
  refine ⟨1,map_one _,Point.pathTerm_one,fun ν _ x _ t => ?_⟩
  rw [map_one,localAd_one,map_zero,smul_zero,add_zero]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem Integrates.add_parameter (hv : Integrates d v) (red : G.Reductive)
    (p : F.Parameter μ) (hg : μ ∈ d.Γ) (hd : d.degree μ ≤ -2) (k : K) :
    Integrates d (v + k • p.vector) := by
  obtain ⟨c,hc,hv,he⟩ := hv
  have hz : Point.specializeAt 0 (rescale p.path k) = 1 := by
    rw [rescale_at, mul_zero,p.path_at,p.zero]
  refine ⟨c * rescale p.path k,by rw [map_mul,hc,hz,mul_one],?_,?_⟩
  · have hp : (rescale p.path k).pathTerm 1 = (k • p.vector).val := by
      apply Dual.ext
      intro b
      rw [Point.pathTerm_apply,Fin.val_one,rescale_coeff,Algebra.algebraMap_self_apply,mul_comm]
      change k * _ = k * p.vector.val.lin b
      rw [p.vector_apply]
    rw [Point.pathTerm_mul hc hz,hv,hp]
    rfl
  intro ν hν x hx t
  have hg' := d.Γ.add_mem hν hg
  have hx' := hx.ad p.vector_weight
  rw [map_mul,rescale_at,p.path_at,localAd_mul]
  constructor
  · intro hn
    have hfix := (he (ν+μ) hg' _ hx' t).2 (by rw [d.degree_add]; omega)
    rw [parameter_linear red p hg hd hν hn hx, map_add,map_smul,hfix,
      (he ν hν x hx t).1 hn,map_add,map_smul,smul_add,smul_smul,mul_comm t k,add_assoc]
  intro hn
  obtain ⟨hs,hex⟩ := d.index_geometry red
  have hb := weight_zero_of_lt_neg4 d hex hs hg' (by rw [d.degree_add]; omega) hx'
  rw [parameter_linear red p hg hd hν (by omega) hx,hb,smul_zero,add_zero]
  exact (he ν hν x hx t).2 hn

theorem Supported.integrates (red : G.Reductive) (hm : 0 < m) (hs : Supported d m v) :
    Integrates d v := by
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨p,hp,_⟩ := r.extend red
  have add (w : G.lie) (hw : Integrates d w) (μ : F.P) :
      Integrates d (w + d.weightProj μ v) := by
    by_cases hz : d.weightProj μ v = 0
    · rw [hz,add_zero]
      exact hw
    obtain ⟨hsg,hg,hd⟩ := hs.negative red hm hz
    have hwt := d.weightProj_weight μ v
    rcases (d.mem_signedRoots μ).mp hsg with ha | ha
    · obtain ⟨k,hk⟩ := hp.plus μ ha _ hwt
      rw [hk]
      exact hw.add_parameter red _ hg hd k
    · obtain ⟨k,hk⟩ := hp.minus (-μ) ha (d.weightProj μ v) (by rwa [neg_neg])
      rw [hk]
      exact hw.add_parameter red _ (by rwa [neg_neg]) (by rwa [neg_neg]) k
  have aux (s : Finset F.P) : Integrates d (∑ μ ∈ s, d.weightProj μ v) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact integrates_zero d
    | @insert μ s hμ ih => rw [Finset.sum_insert hμ,add_comm]; exact add _ ih μ
  rw [← d.adSplit.sum_proj v]
  exact aux _

theorem Integrates.stabilizer_path (red : G.Reductive) (r : d.CascadeParameters)
    (hv : Integrates d v) (hb : G.model.ad r.X v = 0) :
    ∃ c : G.Point K[X], c.pathTerm 1 = v.val ∧
      ∀ t, localAd (Point.specializeAt t c) r.X = r.X := by
  obtain ⟨c,_,hc,he⟩ := hv
  obtain ⟨e,hw⟩ := d.orbit_expansion red
  refine ⟨c,hc,fun t => ?_⟩
  have hsum (x : G.lie) : G.model.ad x v = G.model.ad v x := G.model.ad_symm _ _
  have heq : localAd (Point.specializeAt t c) r.X = r.X + t • G.model.ad r.X v := by
    rw [hsum,CascadeParameters.X,map_sum,map_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← hsum]
    have hn : d.degree (-β.val) ≤ -2 := by
      have hdeg : d.degree (-β.val) = -d.degree β.val := neg_pair _ _
      rw [hdeg,e.degree_root hw _ β.property]
    exact (he _ (d.Γ.neg_mem (e.root_gamma hw _ β.property)) _
      (r.negative red β).2 t).1 hn
  rw [heq,hb,smul_zero,add_zero]

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem path_kills {S : Subgroup (G.Point K)} {c : G.Point K[X]}
    (hc : c.pathTerm 1 = v.val) (he : ∀ t, Point.specializeAt t c ∈ S)
    {a : A} (ha : a ∈ G.rightInvariants S) : v.val.lin a = 0 := by
  have h : c.eval a = C (G.ε a) := by
    apply Polynomial.funext
    intro z
    have hfix : G.regularR (Point.specializeAt z c) a = a := ha _ (he z)
    have hz := G.regular_right a (Point.specializeAt z c) 1
    rw [hfix,one_mul] at hz
    rw [← Point.specializeAt_eval,eval_C]
    exact hz.symm
  rw [← hc,Point.pathTerm_apply,h,coeff_C,ite_eq_right (by decide)]

end
end PhaseTwo.Rigid

