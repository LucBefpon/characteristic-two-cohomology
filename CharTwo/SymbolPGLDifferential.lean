import CharTwo.SymbolPGLTangent

/-!
# The adjoint two-by-two restricted square

The coproduct gives d(ℓ)=ℓ², d(u)=ℓu, d(v)=ℓv. In particular the
differential of any homogeneous polynomial is ℓ times its Euler derivative.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type

abbrev D := (group K).polyD

theorem d_l : (D K).d (l K) = l K^2 := by
  rw [l,J,D,aa,linearJet_square,conv_apply,delta_q]
  simp only [four,term,map_add,pair_tmul]
  change l K*l K + u K*v K +
    (J K (q K ib ia)*J K (q K ic ia)+J K (bb K)*J K (cc K)) = l K ^ 2
  rw [q_comm K ib ia,q_comm K ic ia,jet_bb,zero_mul,add_zero]
  change l K*l K + u K*v K + u K*v K = l K^2
  rw [add_assoc,twice K,add_zero,pow_two]

theorem d_u : (D K).d (u K) = l K * u K := by
  rw [u,J,D,ab,linearJet_square,conv_apply,delta_q]
  simp only [four,term,map_add,pair_tmul]
  change l K*u K + u K*J K (ae K) +
    (J K (q K ib ia)*J K (q K ic ib)+J K (bb K)*J K (ce K)) = l K * u K
  rw [q_comm K ic ib,jet_ae,jet_bc,jet_bb,zero_mul,mul_zero,mul_zero,add_zero,add_zero,add_zero]

theorem d_v : (D K).d (v K) = l K * v K := by
  rw [v,J,D,ac,linearJet_square,conv_apply,delta_q]
  simp only [four,term,map_add,pair_tmul]
  change v K*l K + J K (ae K)*v K +
    (J K (bc K)*J K (q K ic ia)+J K (be K)*J K (cc K)) = l K * v K
  rw [jet_ae,jet_bc,jet_cc,zero_mul,zero_mul,mul_zero,add_zero,add_zero,add_zero,mul_comm]

theorem d_jet (z : B K) : (D K).d (J K z) = l K * J K z := by
  apply jet_induction K (p := fun y => (D K).d y = l K * y) ((d_l K).trans (pow_two _)) (d_u K) (d_v K)
  · rw [map_zero,mul_zero]
  · intro a b ha hb; rw [map_add,ha,hb,mul_add]
  · intro a b ha hb; rw [map_sub,ha,hb,mul_sub]
  · intro r a ha
    rw [show (D K).d (r • a) = r • (D K).d a from (D K).d.toLinearMap.map_smul r a,
      ha,mul_smul_comm]

theorem d_X (i : (group K).Index) : (D K).d (X i) = l K * X i := by
  rw [←(group K).linearJet_coordLift]
  exact d_jet K _

theorem lie_square (z : (group K).lie) :
    lie K ((group K).rsq z) = (lie K z 0) • lie K z := by
  have h (f : B K) : ((group K).rsq z).val.lin f = z.val.lin (aa K) * z.val.lin f := by
    have h' : ((group K).rsq z).val.lin f = (group K).model.atVector z ((D K).d (J K f)) :=
      ((group K).polynomial_d ((group K).jetCovector f) z).symm
    rw [h',d_jet,map_mul,l,lie_jet,lie_jet]
  funext i
  fin_cases i
  · exact h (aa K)
  · exact h (ab K)
  · exact h (ac K)

theorem d_hom {n : ℕ} {p : Q K} (hp : p.IsHomogeneous n) :
    (D K).d p = (n : Q K) * l K * p := by
  have hm (a : (group K).Index →₀ ℕ) (r : K) :
      (D K).d (monomial a r) = ((Finsupp.degree a : ℕ) : Q K) * l K * monomial a r := by
    induction a using Finsupp.induction₂ with
    | zero => rw [monomial_zero',C_eq_algebraMap,Derivation.map_algebraMap,map_zero,Nat.cast_zero,
        zero_mul,zero_mul]
    | add_single i s b _ _ ih =>
      clear * - i s b ih
      induction s with
      | zero => simpa only [Finsupp.single_zero,add_zero] using ih
      | succ n hn =>
        let a := b + Finsupp.single i n
        have he : monomial (b + Finsupp.single i (n+1)) r = monomial a r * X i := by
          rw [X,monomial_mul_monomial,mul_one,Finsupp.single_add,← add_assoc]
        rw [he,Differential.product,d_X,hn,Finsupp.single_add,← add_assoc]
        conv_rhs => rw [map_add,Finsupp.degree_single,Nat.cast_add,Nat.cast_one]
        dsimp only [a]
        ring
  rw [p.as_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he : Finsupp.degree a = n := Int.natCast_inj.mp
    (Vertex.hom_nat.mpr hp (mem_support_iff.mp ha))
  rw [hm,he]

end
end CharTwo.PGL2
