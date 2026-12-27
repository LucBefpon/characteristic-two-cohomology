import CharTwo.SymbolFlag
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cocharacter contraction and strict change of height

A point contracted to the identity by a cocharacter acts on any rational
representation by a unipotent operator which strictly raises the
cocharacter height off the diagonal. The argument compares scalar
polynomials over the infinite ground field. It applies without
finite-dimensionality of the representation.
-/
namespace CharTwo.AffineGroup
open Symbol CharTwo.Lattice Polynomial Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A}

theorem poly_units_ext [Infinite K] {p q : K[X]} (h : ∀ z : Kˣ, p.eval (z : K) = q.eval (z : K)) :
    p = q := by
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_mul,eval_X]
  by_cases hx : x = 0
  · rw [hx,zero_mul,zero_mul]
  · exact congrArg (x * ·) (h (Units.mk0 x hx))

/-- Multiplying the polynomial by a nonnegative power of the variable
cannot produce a nonzero constant if it vanishes at zero. -/
theorem poly_nonpositive [Infinite K] (p : K[X]) (a : K) {m n : ℤ} (h : n ≤ m)
    (hz : p.eval 0 = 0) (he : ∀ z : Kˣ, (↑(z ^ m) : K) * p.eval (z : K) = (↑(z ^ n) : K) * a) :
    a = 0 := by
  have hp : X^(m-n).toNat * p = C a := by
    apply poly_units_ext
    intro z
    rw [eval_mul,eval_pow,eval_X,eval_C]
    apply mul_left_cancel₀ (z ^ n).ne_zero
    rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr h), ← zpow_add, add_sub_cancel, he]
  have h0 := congrArg (eval (0 : K)) hp
  rw [eval_mul,eval_C,hz,mul_zero] at h0
  exact h0.symm

namespace Flag
variable (F : G.Flag)

/-- Conjugation by the selected one-parameter subgroup contracts this
point to the identity, expressed by extension of every regular function. -/
def Contracts (η : F.Y) (g : G.Point K) : Prop :=
  ∀ a : A, ∃ p : K[X], p.eval 0 = G.ε a ∧ ∀ z : Kˣ, p.eval (z : K) =
    (F.T.τ (cocharacter η z) * g * (F.T.τ (cocharacter η z))⁻¹).eval a

theorem contracts_one (η : F.Y) : F.Contracts η 1 := by
  intro a
  refine ⟨C (G.ε a),eval_C,fun z => ?_⟩
  rw [eval_C,mul_one,mul_inv_cancel,Point.one_eval,Algebra.algebraMap_self_apply]

variable {F} {η : F.Y} {g h : G.Point K}

theorem Contracts.mul (hg : F.Contracts η g) (hh : F.Contracts η h) :
    F.Contracts η (g*h) := by
  intro a
  let u (z : Kˣ) := F.T.τ (cocharacter η z)
  have he : ∀ t : A ⊗[K] A, ∃ p : K[X], p.eval 0 =
      productMap (1 : G.Point K).eval (1 : G.Point K).eval t ∧ ∀ z : Kˣ, p.eval (z : K) =
      productMap (u z*g*(u z)⁻¹).eval (u z*h*(u z)⁻¹).eval t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨p,hp,ep⟩ := hx
      obtain ⟨q,hq,eq⟩ := hy
      exact ⟨p+q,by rw [eval_add,hp,hq,map_add],fun z => by rw [eval_add,ep,eq,map_add]⟩
    | tmul x y =>
      obtain ⟨p,hp,ep⟩ := hg x
      obtain ⟨q,hq,eq⟩ := hh y
      refine ⟨p*q,?_,fun z => ?_⟩
      · rw [eval_mul,hp,hq,productMap_apply_tmul,Point.one_eval,Point.one_eval,
          Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply]
      · rw [eval_mul,ep,eq,productMap_apply_tmul]
  obtain ⟨p,hp,ep⟩ := he (G.Δ a)
  refine ⟨p,?_,fun z => ?_⟩
  · rw [← Point.mul_eval,mul_one,Point.one_eval,Algebra.algebraMap_self_apply] at hp
    exact hp
  · rw [ep,← Point.mul_eval]
    change (u z*g*(u z)⁻¹*(u z*h*(u z)⁻¹)).eval a = (u z*(g*h)*(u z)⁻¹).eval a
    simp only [mul_assoc,inv_mul_cancel_left]

def contracting (F : G.Flag) (η : F.Y) : Submonoid (G.Point K) where
  carrier := {g | F.Contracts η g}
  one_mem' := F.contracts_one η
  mul_mem' := Contracts.mul

variable [Infinite K] (d : F.Data) {π : Action K (G.Point K) M}

def RegularCoefficients (π : Action K (G.Point K) M) : Prop :=
  ∀ (f : M →ₗ[K] K) (x : M), ∃ a : A, ∀ g : G.Point K, g.eval a = f (π g x)

theorem cocharacter_eig {i : F.P} {x : M} (hx : x ∈ d.weights.eig π i)
    (η : F.Y) (z : Kˣ) :
    π (F.T.τ (cocharacter η z)) x = (↑(z ^ Lattice.pair i η) : K) • x := by
  have h := (d.weights.mem_eig _).mp hx _ ⟨cocharacter η z,rfl⟩
  change _ = F.T.χ i _ • _ at h
  rwa [F.T.χ_apply,character_pair] at h

theorem cocharacter_proj (s : d.weights.Split π) (η : F.Y) (z : Kˣ) (j : F.P) (x : M) :
    s.proj j (π (F.T.τ (cocharacter η z)) x) = (↑(z ^ Lattice.pair j η) : K) • s.proj j x := by
  have h := s.torus_proj (t := F.T.τ (cocharacter η z)) ⟨_,rfl⟩ j x
  change _ = F.T.χ j _ • _ at h
  rwa [F.T.χ_apply,character_pair] at h

theorem Contracts.strict (hg : F.Contracts η g)
    (s : d.weights.Split π) (reg : RegularCoefficients π) {i : F.P} {x : M}
    (hx : x ∈ d.weights.eig π i) (j : F.P) (hj : Lattice.pair j η ≤ Lattice.pair i η) :
    s.proj j (π g x - x) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro e
  obtain ⟨a,ha⟩ := reg (e.comp (s.proj j)) x
  obtain ⟨p,hp,ep⟩ := hg a
  have h0 : G.ε a = e (s.proj j x) := by
    have h := ha 1
    rw [Point.one_eval,Algebra.algebraMap_self_apply,map_one,one_apply_eq_self] at h
    exact h
  apply poly_nonpositive (p-C (G.ε a)) _ hj (by rw [eval_sub,hp,eval_C,sub_self])
  intro z
  let t := F.T.τ (cocharacter η z)
  have e1 : (↑(z ^ Lattice.pair i η) : K) • (π (t*g*t⁻¹) x - x) = π t (π g x - x) := by
    rw [smul_sub,← map_smul,← cocharacter_eig d hx,map_sub,← mul_apply_eq_comp,← map_mul,
      inv_mul_cancel_right,map_mul,mul_apply_eq_comp]
  rw [eval_sub,ep,eval_C,ha,LinearMap.comp_apply,h0,← map_sub,← map_sub,← smul_eq_mul,
    ← map_smul,← map_smul,e1,cocharacter_proj d s,map_smul,smul_eq_mul]

omit [Infinite K] in
theorem regular_coefficients (G : AffineGroup K A) : RegularCoefficients G.regularL := by
  intro e x
  refine ⟨G.σ ((Dual.ofLin G e).op x),fun g => ?_⟩
  rw [← Point.inv_eval,← G.regular_apply,G.op_regular,inv_inv]
  rfl

omit [Infinite K] in
theorem rational_coefficients (V : G.Representation M) :
    RegularCoefficients (Representation.onPoints V) := by
  intro e x
  exact ⟨Representation.coeff V e x,fun g =>
    Representation.coeff_eval V e (Dual.ofLin G g.eval.toLinearMap) x⟩

end Flag
end
end CharTwo.AffineGroup
