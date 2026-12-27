import CharTwo.LocalLawCurve

/-!
# Specializing polynomial families to a unique extremal term

The equations of a square-zero vector vanish at the special fiber
whenever they vanish away from zero. This also supplies a polynomial
family on the whole affine line with the required special fiber.
-/

namespace CharTwo.Local.Law
open _root_.Polynomial
noncomputable section
set_option autoImplicit false

variable {K W I Λ : Type} [Field K] [Infinite K] [AddCommGroup W] [Module K W]
    (P : Law K W I)

theorem closed (v : K → W) (b : I → K[X])
    (h : ∀ t i, (b i).eval t = P.basis.repr (v t) i)
    (hz : ∀ t : K, t ≠ 0 → P.sq (v t) = 0) (t : K) : P.sq (v t) = 0 := by
  have he (u : K) : (Polynomial.aeval u).comp (MvPolynomial.aeval b) = P.atVector (v u) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, P.atVector_X, Polynomial.coe_aeval_eq_eval, h]
  have ev (u : K) (i : I) :
      (MvPolynomial.aeval b (P.D.d (MvPolynomial.X i))).eval u = P.basis.repr (P.sq (v u)) i := by
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, he]
    exact P.value (v u) i
  apply P.basis.repr.injective
  ext i
  have heq : MvPolynomial.aeval b (P.D.d (MvPolynomial.X i)) = 0 := by
    by_contra hn
    obtain ⟨u,hu,hn⟩ := nonzero_specialization hn
    rw [ev,hz _ hu,map_zero,Finsupp.zero_apply] at hn
    exact hn rfl
  rw [← ev,heq,eval_zero,map_zero,Finsupp.zero_apply]

variable (S : Finset Λ) (v : Λ → W) (d : Λ → ℕ)

omit [Infinite K] in
theorem face_coord (t : K) (i : I) :
    (∑ j ∈ S, X^(d j) * C (P.basis.repr (v j) i)).eval t =
      P.basis.repr (∑ j ∈ S, t^(d j) • v j) i := by
  rw [← Module.Basis.coord_apply, eval_finsetSum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [eval_mul,eval_pow,eval_C,eval_X,map_smul,Module.Basis.coord_apply,smul_eq_mul]

def face (hz : ∀ t : K, t ≠ 0 → P.sq (∑ j ∈ S, t^(d j) • v j) = 0) : Curve P where
  w t := ∑ j ∈ S, t^(d j) • v j
  b i := ∑ j ∈ S, X^(d j) * C (P.basis.repr (v j) i)
  coord := P.face_coord S v d
  zero := P.closed _ _ (P.face_coord S v d) hz

variable {P S v d}

theorem face_one (hz : ∀ t : K, t ≠ 0 → P.sq (∑ j ∈ S, t^(d j) • v j) = 0) :
    (P.face S v d hz).w 1 = ∑ j ∈ S, v j := by simp [face]

theorem face_zero (hz : ∀ t : K, t ≠ 0 → P.sq (∑ j ∈ S, t^(d j) • v j) = 0)
    {a : Λ} (ha : a ∈ S) (hd : d a = 0) (hne : ∀ i ∈ S, i ≠ a → d i ≠ 0) :
    (P.face S v d hz).w 0 = v a := by
  change ∑ j ∈ S, (0 : K)^(d j) • v j = _
  rw [Finset.sum_eq_single_of_mem a ha,hd,pow_zero,one_smul]
  intro i hi h
  rw [zero_pow (hne i hi h),zero_smul]

end
end CharTwo.Local.Law
