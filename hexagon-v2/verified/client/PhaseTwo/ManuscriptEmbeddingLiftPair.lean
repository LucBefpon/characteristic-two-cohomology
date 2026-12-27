import PhaseTwo.ManuscriptEmbeddingLiftTrace

/-!
# Construct the normalized extremal pair
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


theorem exists_pair (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (hd : d.NoDouble) (ht : ρ + ρ = d.rootSum) :
    ∃ r s, Pairing q ρ r s := by
  let := red.domain
  let := G.coordinate_char
  have hp : d.Dominant ρ := by
    intro a ha
    have hb := (q.rho_mem h).2 a ha
    rw [←ht,add_pair] at hb
    omega
  let r := principalMinor red F d ρ hp
  have hm : F.Minor ρ r := principalMinor_spec red F d ρ hp
  have he : r ^ 2 = q.highestRho h := by
    have hf := hm.mul hm
    rw [ht,←sq] at hf
    exact minor_unique red F d hf (top_minor red h)
  obtain ⟨z,hz,hv,hw,y,hy,hw',hs⟩ :=
    LeviCheck.Canonical.exists_extremal_square red d q h hd hc
  obtain ⟨c,hc'⟩ := lowest_scalar h hy hw'
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  let s := a • G.regularL q.representative.n r
  have hzs : z = r*s := by
    apply frobenius_inj A 2
    rw [frobenius_def,frobenius_def,hs,hc',← he,mul_pow,show s = _ from rfl,
      smul_pow,ha,G.regularL_apply,map_pow (Arc.leftPull _)]
    rfl
  have hn : a ≠ 0 := by
    intro h0
    have hs' : s = 0 := by simp only [s,h0,zero_smul]
    rw [hzs,hs',mul_zero,map_zero] at hv
    exact zero_ne_one hv
  have hr : q.parameters.upperChart r = 1 := by
    apply frobenius_inj (MvPolynomial ↥d.roots K) 2
    rw [frobenius_def,←map_pow,he,map_one,SectionData.highestRho,q.topSection_chart]
  refine ⟨r,s,ht,hm,⟨a,hn,rfl⟩,fun g x => ?_⟩
  have h₁ (w : A) : G.ε (q.parameters.traceOp (s*w)) = G.ε w := by
    rw [←recover h hz hw hv w,trace_value h,trace_value h,hzs,
      map_mul q.parameters.upperChart,map_mul q.parameters.upperChart,
      map_mul q.parameters.upperChart,hr,one_mul]
  have eq (v : A) : g.eval v = G.ε (G.regularL g⁻¹ v) := by
    rw [← G.regular_one,G.regular_left,inv_inv,mul_one,G.regular_apply]
  rw [eq,←q.parameters.trace_left q.separates,G.regularL_apply,
    map_mul (Arc.leftPull _),←G.regularL_apply,←mul_apply_eq_comp,←map_mul,inv_mul_cancel,
    map_one,one_apply_eq_self,h₁,eq x]
  rfl

end
end PhaseTwo.ManuscriptEmbedding.Lift
