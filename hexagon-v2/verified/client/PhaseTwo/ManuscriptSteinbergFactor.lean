import PhaseTwo.ManuscriptSteinbergRoot

/-! # Weight-preserving blocks of a root factor and the highest coefficient -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}
variable {D : System d}
open Polynomial

theorem monomial (P : K[X]) (k : ℤ) (h : ∀ m : ℕ, P.coeff m ≠ 0 → (m : ℤ) = k)
    (z : K) : P.eval z = (if 0 ≤ k then z ^ k.toNat else 0) * P.eval 1 := by
  by_cases hk : 0 ≤ k
  · have he : P = C (P.coeff k.toNat) * X ^ k.toNat := by
      ext m
      rw [coeff_C_mul_X_pow]
      by_cases hm : m = k.toNat
      · subst m
        rw [ite_eq_left rfl]
      rw [ite_eq_right (by omega)]
      by_contra hn
      exact hm (by rw [← h m hn,Int.toNat_natCast])
    conv_lhs => rw [he]
    conv_rhs => rhs; rw [he]
    simp only [ite_eq_left hk,eval_mul,eval_C,eval_pow,eval_X,one_pow,one_mul,mul_comm]
  · have he : P = 0 := by
      ext m
      rw [coeff_zero]
      by_contra hn
      exact hk (by rw [← h m hn];exact Int.natCast_nonneg m)
    rw [he,eval_zero,eval_zero,mul_zero]

namespace Highest
variable [Infinite K] (V : Highest F)

theorem exists_weight {a : F.P} (q : F.Parameter a)
    {n : G.Point K} {w : Module.End ℤ F.P} (hn : F.Implements n w)
    (i j : V.I) (z : K) (h : V.mat (q.u z * n) i j ≠ 0) :
    ∃ m : ℕ, V.wt i = w (V.wt j) + (m : ℤ) • a := by
  by_contra! he
  have hp : V.poly q n i j = 0 := by
    ext m
    rw [coeff_zero]
    exact by_contra fun hm => he m (V.weight q hn i j m hm)
  exact h (by rw [← V.poly_eval,hp,eval_zero])

theorem diag_root {a : F.P} (q : F.Parameter a) (ha : d.height a ≠ 0)
    (i : V.I) (z : K) : V.mat (q.u z) i i = 1 := by
  have hm (m : ℕ) (h : (V.poly q 1 i i).coeff m ≠ 0) : (m : ℤ) = 0 := by
    have he : V.wt i = V.wt i + (m : ℤ) • a := V.weight q Implements.one i i m h
    have ht := congrArg d.height he
    rw [d.height_add,eq_comm,add_eq_left,height,Lattice.smul_pair] at ht
    exact (mul_eq_zero.mp ht).resolve_right ha
  have H (y : K) := monomial _ _ hm y
  simp only [le_refl,ite_true,Int.toNat_zero,pow_zero,one_mul,poly_eval,mul_one] at H
  have hz := (H z).trans (H 0).symm
  rwa [q.zero,map_one,Matrix.one_apply_eq] at hz

end Highest

namespace System

def factor (D : System d) (i : Fin F.rank) (z : K) : G.Point K :=
  (D.pin i).plus.u z * (D.pin i).n

variable [Infinite K] (D : System d) (V : Highest F)

theorem factor_weight (k : Fin F.rank) (i j : V.I) (z : K)
    (h : V.mat (D.factor k z) i j ≠ 0) :
    ∃ c : ℤ, V.wt i - V.wt j = c • D.α k := by
  obtain ⟨m,hm⟩ := V.exists_weight _ (D.pin k).implements i j z h
  refine ⟨m - D.pairingAt (V.wt j) k,?_⟩
  rw [hm,reflection_apply,pairingAt,sub_smul]
  abel

theorem factor_block (k : Fin F.rank) (i j : V.I) (z : K) (h : V.wt i = V.wt j) :
    V.mat (D.factor k z) i j =
      (if 0 ≤ D.pairingAt (V.wt j) k then z ^ D.exp (V.wt j) k else 0) *
        V.mat (D.factor k 1) i j := by
  unfold factor
  rw [← V.poly_eval,← V.poly_eval]
  apply monomial
  intro m hm
  have he := V.weight (D.pin k).plus (D.pin k).implements i j m hm
  rw [h,reflection_apply] at he
  have ht := congrArg d.height he
  simp only [height,Lattice.add_pair,Lattice.sub_pair,Lattice.smul_pair] at ht
  apply mul_right_cancel₀ (D.positive k).ne'
  unfold pairingAt height
  omega

end System

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
