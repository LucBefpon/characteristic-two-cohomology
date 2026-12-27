import AstraSprint.Levi
import CharTwo.SymbolAdjunctionCoefficient
import CharTwo.VertexHaarOperator

/-!
# Propagation of square coefficients under a canonical trace

Use a linear trace with values in squares, before taking square roots.
On a simple root subgroup the commutation error is the parameter times
a square. A polynomial identity separates that term by differentiation.
This works for a specified coefficient of a specified vector. In
particular the trace need not commute with the full group action.
-/

namespace LeviCheck
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CharP K 2] [Infinite K]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {L : AffineGroup K A} {F : L.Flag} {d : F.Data}

open Polynomial in
/-- The two summands occupy respectively even and odd powers of the parameter. -/
theorem separate_square_terms (p q r : K[X])
    (h : ∀ t : K, (p.eval t)^2 + t * (q.eval t)^2 = (r.eval t)^2) :
    ∀ t : K, (p.eval t)^2 = (r.eval t)^2 := by
  have eq : p ^ 2 + X * q ^ 2 = r ^ 2 := by
    apply Polynomial.funext
    intro t
    rw [eval_add, eval_mul, eval_X, eval_pow, eval_pow, eval_pow, h]
  have sq_zero (f : K[X]) : derivative (f ^ 2) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero K 2, map_zero, zero_mul, zero_mul]
  have e := congrArg derivative eq
  rw [map_add, sq_zero, sq_zero, derivative_mul, derivative_X,
    sq_zero, mul_zero, add_zero, one_mul, zero_add] at e
  rw [e, mul_zero, add_zero] at eq
  intro t
  rw [← eval_pow, ← eval_pow, eq]

variable (X : L.AlgebraAction B)

/-- The square of an arbitrary vector has the square of its weight component
at the doubled weight. -/
theorem proj_square [Nontrivial B] (d : F.Data) (i : F.P) (x : B) :
    (d.split X.rep).proj (i+i) (x^2) = ((d.split X.rep).proj i x)^2 := by
  let : CharP B 2 := (Algebra.charP_iff K B 2).mp inferInstance
  let s := d.split X.rep
  rw [← s.sum_proj x, ← frobenius_def, map_sum, map_sum, map_sum, ← frobenius_def, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hw := s.weight_proj j x
  have hw₂ : (s.proj j x)^2 ∈ d.weight X.rep (j+j) := by
    rw [sq]
    exact d.weight_mul X hw hw
  by_cases hi : i = j
  · subst j
    rw [s.proj_same hw]
    exact s.proj_same hw₂
  have hne : i+i ≠ j+j := by
    intro e
    apply hi
    funext k
    have eq := congrFun e k
    simp only [Pi.add_apply] at eq
    omega
  rw [s.proj_other hi hw, map_zero]
  exact s.proj_other hne hw₂

omit [CharP K 2] [Infinite K] in
theorem act_square (g : L.Point K) (x : B) :
    X.rep.onPoints g (x^2) = (X.rep.onPoints g x)^2 := by
  rw [X.act_rep, X.act_rep, map_pow]

/-- A parameter acts affinely on the trace section. We need the resulting
identity only on D, the space of sections of a doubled line bundle. -/
def RootTrace (D : Submodule K B) (T : B →ₗ[K] B) {a : F.P} (p : F.Parameter a) : Prop :=
  ∀ x ∈ D, ∃ b : B, ∀ t : K, T (X.rep.onPoints (p.u t) x) =
    X.rep.onPoints (p.u t) (T x) + t • X.rep.onPoints (p.u t) (b ^ 2)

/-- Generation by the torus and the two signs of each simple root. -/
def Generates (p : d.RootGroups) : Prop :=
  ∀ H : Subgroup (L.Point K), F.T.τ.range ≤ H →
    (∀ a (ha : a ∈ d.roots), a ∈ simpleRoots d.roots → ∀ t,
      (p.root a ha).plus.u t ∈ H ∧ (p.root a ha).minus.u t ∈ H) → H = ⊤

/-- Data used for one application of the trace. -/
structure CanonicalTrace (p : d.RootGroups) (D : Submodule K B) (T : B →ₗ[K] B) : Prop where
  stable : Weights.Stable X.rep.onPoints D
  square : ∀ x ∈ D, ∃ y : B, y^2 = T x
  fixes : ∀ y : B, T (y^2) = y^2
  torus : ∀ g ∈ d.weights.torus, ∀ x, T (X.rep.onPoints g x) = X.rep.onPoints g (T x)
  simple : ∀ a (ha : a ∈ d.roots), a ∈ simpleRoots d.roots →
    RootTrace X D T (p.root a ha).plus ∧ RootTrace X D T (p.root a ha).minus

namespace CanonicalTrace

variable {X} {p : d.RootGroups} {D : Submodule K B} {T : B →ₗ[K] B}
  (c : CanonicalTrace X p D T)

omit [Infinite K] [CharP K 2] in
private theorem scalar_along {a : F.P} (u : F.Parameter a) (g l : L.Point K) (a₀ : A) :
    ∃ r : Polynomial K, ∀ t, r.eval t = (g * u.u t * l).eval a₀ := by
  obtain ⟨r, hr⟩ := u.regular (L.regularL g⁻¹ (L.regularR l a₀))
  refine ⟨r, fun t => ?_⟩
  rw [hr, ← L.regular_apply, L.regular_left, inv_inv, L.regular_right, L.regular_apply]

omit [Infinite K] [CharP K 2] in
private theorem orbit_along {a : F.P} (u : F.Parameter a) (V : L.Representation B)
    (f : B →ₗ[K] K) (g : L.Point K) (x : B) :
    ∃ r : Polynomial K, ∀ t, r.eval t = f (V.onPoints g (V.onPoints (u.u t) x)) := by
  obtain ⟨r, hr⟩ := u.regular (V.coeff (f.comp (V.onPoints g)) x)
  exact ⟨r, fun t => (hr t).trans (V.coeff_eval _ (L.pointDual (u.u t)) x)⟩

include c in
/-- Move the trace past an arbitrary word in the generators, if its
coefficient on the original orbit is a regular square. -/
theorem propagate (gen : Generates p) {x : B} (hx : x ∈ D)
    (f f₀ : B →ₗ[K] K) (hff : ∀ y : B, f (y^2) = (f₀ y)^2)
    (a₀ : A) (he : ∀ l : L.Point K, f (T (X.rep.onPoints l x)) = (l.eval a₀)^2) :
    ∀ g : L.Point K, f (X.rep.onPoints g (T x)) = (g.eval a₀)^2 := by
  let R := X.rep.onPoints
  let P (g : L.Point K) := ∀ l : L.Point K, f (R g (T (R l x))) = ((g*l).eval a₀)^2
  have h1 : P 1 := by
    intro l
    rw [map_one, one_apply_eq_self, one_mul]
    exact he l
  let H : Subgroup (L.Point K) := {
    carrier := {k | ∀ g, P (g*k) ↔ P g}
    one_mem' := fun g => by rw [mul_one]
    mul_mem' := fun {k j} hk hj g => by rw [← mul_assoc, hj, hk]
    inv_mem' := fun {k} hk g => by simpa only [inv_mul_cancel_right] using (hk (g*k⁻¹)).symm }
  have htor (k : L.Point K) (hk : k ∈ F.T.τ.range) (g : L.Point K) (hg : P g) : P (g*k) := by
    intro l
    have h := hg (k*l)
    rw [map_mul R k, mul_apply_eq_comp, c.torus k hk, ← mul_assoc] at h
    rw [map_mul, mul_apply_eq_comp]
    exact h
  have hsimple {a : F.P} (u : F.Parameter a) (hu : RootTrace X D T u)
      (g : L.Point K) (hg : P g) (l : L.Point K) :
      ∀ t : K, f (R (g * u.u t) (T (R l x))) = ((g * u.u t * l).eval a₀)^2 := by
    have hl := c.stable l x hx
    obtain ⟨b, hb⟩ := hu (R l x) hl
    obtain ⟨y, hy⟩ := c.square _ hl
    obtain ⟨r, hr⟩ := scalar_along u g l a₀
    obtain ⟨q, hq⟩ := orbit_along u X.rep f₀ g b
    obtain ⟨s, hs⟩ := orbit_along u X.rep f₀ g y
    have eq (t : K) : (s.eval t)^2 + t * (q.eval t)^2 = (r.eval t)^2 := by
      have h := hg (u.u t * l)
      rw [map_mul R (u.u t), mul_apply_eq_comp, hb, ← hy, map_add,
        map_smul, map_add, map_smul, ← mul_assoc] at h
      rw [hr, hq, hs, ← h]
      simp only [R, act_square, hff, smul_eq_mul]
    intro t
    rw [map_mul, mul_apply_eq_comp, ← hy, ← hr, ← separate_square_terms s q r eq t, hs]
    simp only [R, act_square, hff]
  have hmem {a : F.P} (u : F.Parameter a) (hu : RootTrace X D T u)
      (t : K) : u.u t ∈ H := by
    intro g
    refine ⟨fun h => ?_, fun h l => hsimple u hu g h l t⟩
    have h' : P (g * u.u t * u.u t) := fun l => hsimple u hu _ h l t
    rwa [mul_assoc, ← u.add, CharTwo.add_self_eq_zero, u.zero, mul_one] at h'
  have hH : H = ⊤ := by
    apply gen
    · intro k hk g
      refine ⟨fun h => ?_, htor k hk g⟩
      simpa only [mul_inv_cancel_right] using htor _ (F.T.τ.range.inv_mem hk) _ h
    · intro a ha hs t
      exact ⟨hmem _ (c.simple a ha hs).1 t, hmem _ (c.simple a ha hs).2 t⟩
  intro g
  have hm : g ∈ H := hH.symm ▸ Subgroup.mem_top g
  have hg : P g := by simpa only [one_mul] using (hm 1).mpr h1
  simpa only [map_one, one_apply_eq_self, mul_one] using hg 1

-- Private declarations are audited here while in scope.
#check @scalar_along
#print axioms scalar_along
#check @orbit_along
#print axioms orbit_along

end CanonicalTrace
end
end LeviCheck
