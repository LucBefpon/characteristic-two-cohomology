import CharTwo.LocalDifferentialCharacter
import CharTwo.SymbolTorusVelocity

/-!
# Differentiation of the rank-one Gauss identity

The coefficients of the cocharacter curve are extracted at the
identity of the multiplicative group. The argument applies even in
characteristic two where the coroot may have zero derivative.
-/

namespace CharTwo.Symbol.RationalPath
open _root_.Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type} [Field K] {f : K → K} {a b c : K}

theorem Leading.unique [Infinite K] {n : ℕ} (h : Leading n f a) (k : Leading n f b) :
    a = b := by
  obtain ⟨p,q,hq,hp,h⟩ := h
  obtain ⟨r,s,hs,hr,k⟩ := k
  have he : s*p = q*r := by
    apply AffineGroup.poly_units_ext
    intro t
    apply mul_left_cancel₀ (pow_ne_zero n t.ne_zero)
    rw [eval_mul,eval_mul,mul_left_comm,← h,mul_left_comm ((t : K) ^ n),← k,mul_left_comm]
  have he' := congrArg (eval 0) he
  rw [eval_mul,eval_mul,hp,hr,mul_left_comm] at he'
  exact mul_left_cancel₀ hs (mul_left_cancel₀ hq he')

theorem First.unique [Infinite K] (h : First f a b) (k : First f a c) : b = c :=
  Leading.unique h k

theorem First.comp_zero (h : First f 0 1) (p : K[X]) :
    First (fun t => p.eval (f t)) (p.coeff 0) (p.coeff 1) := by
  induction p using Polynomial.induction_on with
  | C b =>
    simp only [eval_C,coeff_C,ite_eq_right one_ne_zero]
    exact First.constant _
  | add p q hp hq =>
    simp only [eval_add,coeff_add]
    exact hp.add hq
  | monomial n b ih =>
    rw [pow_succ,← mul_assoc,coeff_mul_X_zero,coeff_mul_X]
    simpa only [eval_mul,eval_X,mul_one,zero_mul,mul_zero,add_zero] using ih.mul h

theorem unitLine_power (z : ℤ) :
    First (fun t => ((unitLine (1 : K) t ^ z : Kˣ) : K)) 1 (z : K) := by
  induction z using Int.induction_on with
  | zero =>
    simp only [zpow_zero,Units.val_one,Int.cast_zero]
    exact First.constant _
  | succ i hi =>
    simp only [zpow_add,zpow_one,Units.val_mul,Int.cast_add,Int.cast_one]
    simpa only [one_mul,Int.cast_natCast,add_comm] using hi.mul (unitLine_first (1:K))
  | pred i hi =>
    simp only [sub_eq_add_neg,zpow_add,zpow_neg,zpow_one,Units.val_mul,Int.cast_add,
      Int.cast_neg,Int.cast_one]
    simpa only [one_mul,Int.cast_neg,Int.cast_natCast,zpow_neg,add_comm] using hi.mul (unitLine_inv (1:K))

theorem unitLine_delta [CharP K 2] :
    First (fun t : K => (unitLine 1 t : K) + 1) 0 1 := by
  have h := (unitLine_first (1:K)).add (First.constant 1)
  rwa [twice K,add_zero] at h

theorem unitLine_inverse_delta [CharP K 2] :
    First (fun t : K => (↑((unitLine 1 t)⁻¹) : K) + 1) 0 1 := by
  have h := (unitLine_inv (1:K)).add (First.constant 1)
  rwa [twice K,add_zero,neg_eq_of_add_eq_zero_left (twice K (1:K))] at h

end
end CharTwo.Symbol.RationalPath

namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Symbol.RationalPath CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {v : G.lie} {f : K → G.Point K} {r : ℕ} {T : G.Torus r}

theorem HasVelocity.conj (h : HasVelocity f v) (g : G.Point K) :
    HasVelocity (fun t => g * f t * g⁻¹) (localAd g v) := by
  intro a
  have hh := h ((conjugate g⁻¹).pull a)
  simp only [localAd_pull,Hom.counit] at hh
  exact hh

variable [Infinite K]

theorem HasVelocity.toral {y : Lattice r}
    (h : HasVelocity (fun t => T.τ (cocharacter y (unitLine 1 t))) v) :
    v ∈ subgroupLie T.τ.range := by
  intro z hz
  have ho := hz 1 T.τ.range.one_mem
  rw [Point.one_eval,Algebra.algebraMap_self_apply] at ho
  have hh := h z
  unfold Symbol.RationalPath.First at hh
  exact hh.vanish (fun t => sub_eq_zero.mpr ((hz _ ⟨_,rfl⟩).trans ho.symm))

theorem HasVelocity.pairing {y : Lattice r}
    (h : HasVelocity (fun t => T.τ (cocharacter y (unitLine 1 t))) v) (a : Lattice r) :
    T.dChar a v = (Lattice.pair a y : K) := by
  have hh := h (T.charLift a)
  simp only [T.charLift_eval,T.charLift_origin,character_pair] at hh
  exact hh.unique (unitLine_power _)

variable [CharP K 2] {F : G.Flag} {a : F.P}

theorem HasVelocity.comp {u : K → K} (p : F.Parameter a)
    (h : Symbol.RationalPath.First u 0 1) : HasVelocity (fun t => p.u (u t)) p.vector := by
  intro z
  have hh := h.comp_zero (p.path.eval z)
  simp only [Polynomial.coeff_zero_eq_eval_zero,← Point.specializeAt_eval,p.path_at,p.zero,
    Point.one_eval,Algebra.algebraMap_self_apply,← p.vector_apply] at hh
  exact hh

end
end CharTwo.AffineGroup
