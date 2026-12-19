import CharTwo.SymbolNaturality
import CharTwo.SymbolPolyGrading

/-!
# Velocity on the restricted nullcone

An inversion-fixed family through the identity automatically gives a
morphism to the restricted nullcone by differentiation, even if the group
scheme is singular. For smooth groups this evaluation agrees with taking
initial coefficients. Dominance and reducedness off the vertex give the
high-degree detection needed for clearing.
-/

namespace CharTwo.AffineGroup
open Symbol MvPolynomial Vertex
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] (G : AffineGroup K A)

/-- A family of involutions through the identity, with coefficients in B. -/
abbrev Arc (B : Type) [CommRing B] [Algebra K B] :=
  Curve K G.σ.toRingHom G.m B

namespace Arc
variable {G} (c : G.Arc B)

/-- The image of a Tate class under evaluation of the family. -/
def evaluate [CharP K 2] : G.T →ₐ[K] Polynomial B :=
  let := G.coordinate_char
  { __ := c.E
    commutes' := fun k => by
      change c.family (algebraMap K A k) = _
      exact c.family.commutes k }

abbrev order [CharP K 2] : ℕ → Ideal G.T := along c.evaluate.toRingHom

variable [CharP K 2] [Algebra.FiniteType K A]

/-- The derivative of the family on polynomial functions on the Lie algebra. -/
def derivative : G.Q →ₐ[K] B := c.velocity.comp G.fromPolynomial

theorem derivative_X (i : G.Index) :
    c.derivative (X i) = (c.family (G.coordLift i)).coeff 1 := by
  rw [derivative, AlgHom.comp_apply, G.coordLift_term]
  exact c.velocity_term _

theorem derivative_d (p : G.Q) : c.derivative (G.polyD.d p) = 0 := by
  let := G.coordinate_char
  rw [derivative, AlgHom.comp_apply, ← G.fromPolynomial_chain]
  exact c.velocity_kill G.inversionTangent _

theorem derivative_equations : G.polyD.equations ≤ RingHom.ker c.derivative := by
  apply Ideal.span_le.mpr
  rintro _ ⟨p, rfl⟩
  exact c.derivative_d p

variable [IsReduced B]

/-- Pullback from the reduced restricted nullcone to the parameter algebra. -/
def coneVelocity : G.Cone →ₐ[K] B :=
  Ideal.Quotient.liftₐ _ c.derivative fun x hx => by
    obtain ⟨n, hn⟩ := hx
    have he : c.derivative (x^n) = 0 := c.derivative_equations hn
    rw [map_pow] at he
    exact IsNilpotent.eq_zero (show IsNilpotent (c.derivative x) from ⟨n, he⟩)

theorem coneVelocity_restrict (p : G.Q) :
    c.coneVelocity (G.polyD.restrict p) = c.derivative p := rfl

/-- Evaluation of a class on the derivative of the family. -/
def polyEv : G.polyD.H →ₐ[K] B := c.coneVelocity.comp G.polyD.eval

theorem polyEv_cls (z : G.polyD.cycles) :
    c.polyEv (G.polyD.cls z) = c.derivative z.val := rfl

theorem polyEv_square (i : G.Index) :
    c.polyEv (squareClass G.polyD i) = (c.family (G.coordLift i)).coeff 1 ^ 2 := by
  rw [squareClass, polyEv_cls]
  change c.derivative (X i ^ 2) = _
  rw [map_pow, derivative_X]

theorem polyEv_adic (smooth : G.Smooth) [CharP A 2] (x : G.adicD.H) :
    c.polyEv (G.adicCohomologyIso smooth x) = c.ev G.inversionTangent x := by
  obtain ⟨z, rfl⟩ := G.adicD.cls_surjective x
  change c.velocity (G.fromPolynomial (G.adicIso smooth z.val)) = c.velocity z.val
  rw [G.fromPolynomial_adicIso]

theorem polyEv_initial (smooth : G.Smooth) {q : ℕ} (a : Frontier.Tate.fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) :
    c.polyEv (G.polyD.cls (G.initialCycle smooth a ha)) = (c.family a.val).coeff q := by
  change c.velocity (G.fromPolynomial (G.adicIso smooth (term (adic G.m) q a.val ha))) = _
  rw [G.fromPolynomial_adicIso]
  exact c.velocity_term ha

theorem evalH_initial (smooth : G.Smooth) {q : ℕ} (a : Frontier.Tate.fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) :
    c.coneVelocity (G.evalH (G.initialClass smooth a ha)) = (c.family a.val).coeff q := by
  rw [G.evalH_compare, G.initialClass_poly smooth a ha]
  exact c.polyEv_initial smooth a ha

/-- High-degree detection on polynomial cohomology by the velocity. -/
def Detect (r : ℕ) : Prop :=
  ∀ n ≥ r, ∀ y ∈ polyPiece G.polyD n, c.polyEv y = 0 → y = 0

theorem detects_high (dom : Function.Injective c.coneVelocity)
    [IsReduced ↥(Puncture G.polyD)] : ∃ r, c.Detect r := by
  obtain ⟨r, hr⟩ := poly_high_detection G.model.quadratic
  exact ⟨r, fun n hn y hy he => hr n hn y hy (dom (he.trans (map_zero _).symm))⟩

theorem detects_adic (smooth : G.Smooth) [CharP A 2] {r : ℕ} (det : c.Detect r) :
    c.DetectFrom G.inversionTangent r := by
  intro n hn y hy he
  apply (map_eq_zero_iff (G.adicCohomologyIso smooth) (G.adicCohomologyIso smooth).injective).mp
  exact det n hn _ ((G.adicCohomology_grade smooth n y).mpr hy)
    ((c.polyEv_adic smooth y).trans he)

/-- A nonzero denominator at the generic velocity gives a nonempty puncture. -/
theorem nontrivial_puncture {i : G.Index} (hi : (c.family (G.coordLift i)).coeff 1 ≠ 0) :
    Nontrivial ↥(Puncture G.polyD) := by
  refine ⟨Vertex.restrict G.polyD 1, 0, fun he => ?_⟩
  obtain ⟨n, hn⟩ := (Vertex.Cover.res_ker (squareClass G.polyD) 1).mp he i
  have hz := congrArg c.polyEv hn
  rw [mul_one, map_pow, map_zero, c.polyEv_square, ← pow_mul] at hz
  exact hi (IsNilpotent.eq_zero ⟨_, hz⟩)

end Arc
end
end CharTwo.AffineGroup
