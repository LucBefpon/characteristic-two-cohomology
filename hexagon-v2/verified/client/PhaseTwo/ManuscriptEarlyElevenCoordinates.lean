import PhaseTwo.ManuscriptEarlyElevenParabolic

/-! # Conjugation on the full cochain coordinates -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension2C.ParabolicNonzeroWeights CharTwo.Extension2C.ParabolicWeylLift
open MvPolynomial

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem scale_eval {S : Finset F.P} {f : subQ (K := K) F S}
    (hf : f ∈ weightPart F S a) (t : TorusPoints K F.rank) (x : SubIndex F S → K) :
    aeval (fun i => (character (idxWeight S i) t : K) * x i) f =
      (character a t : K) * aeval x f := by
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hf m (MvPolynomial.mem_support_iff.mp hm)
  rw [← hw, aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  have hch (s : Finset (SubIndex F S)) :
      ∏ k ∈ s, ((character (idxWeight S k) t : K) * x k) ^ m k =
      (character (∑ k ∈ s, (m k : ℤ) • idxWeight S k) t : K) * ∏ k ∈ s, x k ^ m k := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [character_zero]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
        character_add, Units.val_mul, ih, mul_pow, character_smul, ← Units.val_pow_eq_pow_val,
        ← zpow_natCast]
      ring
  have hwt : monomialWeight S m = ∑ k ∈ m.support, (m k : ℤ) • idxWeight S k := by
    unfold monomialWeight
    rw [Finset.sum_subset (Finset.subset_univ m.support) (fun k _ hk => by
      rw [Finsupp.notMem_support_iff.mp hk]; simp)]
    rw [Fintype.sum_sum_type]
    simp [idxWeight]
  rw [hch m.support, hwt]
  ring

theorem adjoint_of_weight (hp : p.RootSpaces) (ht : F.T.SelfCentralizing) {f : G.Q}
    (hf : fullModelEquivQ p hp ht f ∈ weightPart F d.signedRoots a)
    (t : TorusPoints K F.rank) :
    G.adjoint.act (F.T.τ t) f = (character a t : K) • f := by
  apply sub_eq_zero.mp
  apply (Highest.atVector_eq_zero_iff _).mp
  intro v
  have hu : fullCoords p hp ht (localAd (F.T.τ t)⁻¹ v) = fun i =>
      (character (idxWeight d.signedRoots i) t : K) * fullCoords p hp ht v i :=
    funext (fullCoords_localAd_torus_inv p hp ht t v)
  rw [map_sub, map_smul, smul_eq_mul, Highest.atVector_adjoint_act,
    ← fullModelEquivQ_atVector p hp ht _ _, ← fullModelEquivQ_atVector p hp ht v f,
    hu, scale_eval hf, sub_self]

end
end PhaseTwo.Manuscript.Parabolic
