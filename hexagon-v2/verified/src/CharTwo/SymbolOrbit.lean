import CharTwo.SymbolTranslations
import CharTwo.SymbolArcComparison

/-!
# Conjugating an involution curve by the universal point

For a polynomial curve `x(t)` the evaluation used in the article is built
as an actual coordinate-algebra homomorphism `a ↦ a(g x(t) g⁻¹)`.
Specialization works over every test algebra. Pullback by conjugation on
the Tate ring becomes left translation on coefficients.
-/

namespace CharTwo.AffineGroup
open Symbol Polynomial Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] {G : AffineGroup K A}

namespace Arc

/-- Specialize a polynomial over a test algebra at a base-field value. -/
def atScalar (R : Type) [CommRing R] [Algebra K R] (t : K) : R[X] →ₐ[K] R where
  __ := evalRingHom (algebraMap K R t)
  commutes' _ := eval_C

theorem atScalar_eval (t : K) (p : R[X]) :
    atScalar R t p = p.eval (algebraMap K R t) := rfl

theorem atScalar_zero (p : R[X]) : atScalar R (0 : K) p = p.coeff 0 := by
  rw [atScalar_eval, map_zero, coeff_zero_eq_eval_zero]

theorem atScalar_C (t : K) (a : R) : atScalar R t (C a) = a := eval_C

theorem atScalar_map (t : K) (p : K[X]) :
    atScalar R t (mapAlgHom (Algebra.ofId K R) p) = algebraMap K R (p.eval t) :=
  (eval_map (algebraMap K R) _).trans (eval₂_at_apply _ _)

variable (c : G.Arc K)

/-- A field-valued point of the involution curve. -/
def specialize (t : K) : G.Point K := ⟨(atScalar K t).comp c.family⟩

theorem specialize_eval (t : K) (a : A) : (c.specialize t).eval a = (c.family a).eval t := by
  change atScalar K t (c.family a) = _
  rw [atScalar_eval, Algebra.algebraMap_self_apply]

theorem specialize_inv (t : K) : (c.specialize t)⁻¹ = c.specialize t := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [Point.inv_eval, specialize_eval, specialize_eval]
  exact congrArg (Polynomial.eval t) (c.invariant a)

theorem coeff_zero (a : A) : (c.family a).coeff 0 = G.ε a := by
  have h := c.center _ (G.centered_mem a)
  rw [G.centered_apply, map_sub, AlgHom.commutes, coeff_sub] at h
  exact (sub_eq_zero.mp h).trans coeff_C_zero

theorem specialize_zero : c.specialize 0 = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [specialize_eval, ← coeff_zero_eq_eval_zero, coeff_zero, Point.one_eval,
    Algebra.algebraMap_self_apply]

/-- Extend the coefficients of the curve to a test algebra. -/
def over (R : Type) [CommRing R] [Algebra K R] : G.Point R[X] :=
  ⟨(mapAlgHom (Algebra.ofId K R)).comp c.family⟩

theorem over_inv : (c.over R)⁻¹ = c.over R := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  exact congrArg (mapAlgHom (Algebra.ofId K R)) (c.invariant a)

theorem over_atScalar (t : K) : Point.extend (atScalar R t) (c.over R) =
    base R (c.specialize t) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  change atScalar R t (mapAlgHom (Algebra.ofId K R) (c.family a)) =
    algebraMap K R ((c.specialize t).eval a)
  rw [atScalar_map, specialize_eval]

def conjugated (g : G.Point R) : G.Point R[X] :=
  Point.extend CAlgHom g * c.over R * (Point.extend CAlgHom g)⁻¹

theorem conjugated_inv (g : G.Point R) : (c.conjugated g)⁻¹ = c.conjugated g := by
  rw [conjugated, mul_inv_rev, inv_inv, mul_inv_rev, c.over_inv, mul_assoc]

theorem conjugated_atScalar (g : G.Point R) (t : K) :
    Point.extend (atScalar R t) (c.conjugated g) = g * base R (c.specialize t) * g⁻¹ := by
  have he : Point.extend (atScalar R t) (Point.extend CAlgHom g) = g :=
    Point.ext (AlgHom.ext fun a => atScalar_C t (g.eval a))
  rw [conjugated, map_mul, map_mul, map_inv, he, c.over_atScalar]

/-- The curve of involutions conjugated by the tautological group point. -/
def orbit : G.Arc A where
  family := (c.conjugated G.generic).eval
  invariant a := congrArg (fun x : G.Point A[X] => x.eval a) (c.conjugated_inv G.generic)
  center a ha := by
    rw [← atScalar_zero (K := K), ← Point.extend_eval, c.conjugated_atScalar,
      c.specialize_zero, base_one, mul_one, mul_inv_cancel, Point.one_eval,
      (G.mem_m a).mp ha, map_zero]

theorem orbit_at (a : A) (t : K) :
    (c.orbit.family a).eval (algebraMap K A t) =
      (G.generic * base A (c.specialize t) * G.generic⁻¹).eval a :=
  congrArg (fun x : G.Point A => x.eval a) (c.conjugated_atScalar G.generic t)

theorem orbit_one (a : A) : (c.orbit.family a).eval 1 =
    (G.generic * base A (c.specialize 1) * G.generic⁻¹).eval a := by
  simpa only [map_one] using c.orbit_at a 1

theorem conjugated_extend (g : G.Point A) (f : A →ₐ[K] R) :
    Point.extend (mapAlgHom f) (c.conjugated g) = c.conjugated (Point.extend f g) := by
  have h₁ : Point.extend (mapAlgHom f) (Point.extend CAlgHom g) =
      Point.extend CAlgHom (Point.extend f g) := by
    apply Point.ext
    exact AlgHom.ext fun _ => map_C f.toRingHom
  have h₂ : Point.extend (mapAlgHom f) (c.over A) = c.over R := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change ((mapAlgHom f).comp (mapAlgHom (Algebra.ofId K A))) (c.family a) =
      mapAlgHom (Algebra.ofId K R) (c.family a)
    rw [mapAlgHom_comp, show f.comp (Algebra.ofId K A) = Algebra.ofId K R from
      AlgHom.ext f.commutes]
  rw [conjugated, conjugated, map_mul, map_mul, map_inv, h₁, h₂]

/-- The orbit evaluation formula holds after arbitrary base change,
including to nonreduced test algebras. -/
theorem orbit_eval (g : G.Point R) (a : A) :
    mapAlgHom g.eval (c.orbit.family a) = (c.conjugated g).eval a :=
  congrArg (fun x : G.Point R[X] => x.eval a) (c.conjugated_extend G.generic g.eval)

theorem orbit_at_identity (a : A) :
    mapAlgHom G.ε (c.orbit.family a) = c.family a := by
  have h := c.orbit_eval (1 : G.Point K) a
  rw [conjugated, map_one, inv_one, one_mul, mul_one] at h
  refine h.trans ?_
  change (c.family a).map (algebraMap K K) = _
  rw [Algebra.algebraMap_self, Polynomial.map_id]

theorem orbit_conjugate (g : G.Point K) (a : A) :
    c.orbit.family ((conjugate g).pull a) = mapAlgHom (leftPull g) (c.orbit.family a) := by
  change ((conjugate g).point (c.conjugated G.generic)).eval a =
    (Point.extend (mapAlgHom (leftPull g)) (c.conjugated G.generic)).eval a
  rw [conjugate_point, c.conjugated_extend]
  have h : Point.extend (leftPull g) G.generic = (base A g)⁻¹ * G.generic := rfl
  rw [h, conjugated, conjugated, map_mul, map_inv, extend_base]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

variable [CharP K 2]

theorem orbit_injective (detect : ∀ a : fixedRing G.σ.toRingHom,
    (G.generic * base A (c.specialize 1) * G.generic⁻¹).eval a.val = 0 →
    ∃ b, b + G.σ b = a.val) : Function.Injective c.orbit.evaluate := by
  let := G.coordinate_char
  exact c.orbit.E_injective (fun a h => detect a ((c.orbit_one _).symm.trans h))

theorem orbit_act (g : G.Point K) (x : G.T) :
    c.orbit.evaluate (actT g x) = mapAlgHom (leftPull g) (c.orbit.evaluate x) := by
  obtain ⟨a, rfl⟩ := cls_surjective _ x
  exact c.orbit_conjugate g a.val

theorem orbit_act_coeff (g : G.Point K) (x : G.T) (n : ℕ) :
    (c.orbit.evaluate (actT g x)).coeff n = leftPull g ((c.orbit.evaluate x).coeff n) := by
  rw [c.orbit_act]
  exact coeff_map _ n

theorem orbit_order_stable (g : G.Point K) {n : ℕ} {x : G.T} (hx : x ∈ c.orbit.order n) :
    actT g x ∈ c.orbit.order n := by
  apply mem_along.mpr
  apply X_pow_dvd_iff.mpr
  intro j hj
  change (c.orbit.evaluate (actT g x)).coeff j = 0
  have hz : (c.orbit.evaluate x).coeff j = 0 := X_pow_dvd_iff.mp (mem_along.mp hx) j hj
  rw [orbit_act_coeff, hz, map_zero]

end Arc
end
end CharTwo.AffineGroup
