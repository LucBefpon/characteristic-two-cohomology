import CharTwo.SymbolSectionCount
import CharTwo.ConeAction
import CharTwo.SymbolSectionTests

/-!
# The genuine tangent orbit and evaluation of sections

The derivative of the conjugated family at a ground-field point is
the adjoint translate of its velocity. Density on the reduced nullcone
passes to the full section ring by clearing principal denominators.
The point stabilizer of the derivative fixes those section values.
-/
namespace CharTwo.AffineGroup.Arc
open Vertex Symbol MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  (c : G.Arc K)

theorem orbit_coeff_point (g : G.Point K) (a : A) (q : ℕ) :
    g⁻¹.eval ((c.orbit.family a).coeff q) = (c.family ((conjugate g).pull a)).coeff q := by
  have h := G.regular_left ((c.orbit.family a).coeff q) g 1
  rw [mul_one,G.regular_one,G.regularL_apply,G.regular_apply] at h
  rw [← h,← c.orbit_at_identity,c.orbit_conjugate]
  refine Eq.trans ?_ (Polynomial.coeff_map G.ε.toRingHom q).symm
  exact congrArg G.ε (Polynomial.coeff_map (leftPull g).toRingHom q).symm

variable [CharP K 2] [Algebra.FiniteType K A]

/-- The ground-field velocity is translated by the differential of
conjugation, with the inverse prescribed by the regular left action. -/
theorem derivative_point (g : G.Point K) (p : G.Q) :
    g⁻¹.eval (c.orbit.derivative p) =
      G.model.atVector ((conjugate g).tangent c.tangent) p := by
  have he : g⁻¹.eval.comp c.orbit.derivative =
      G.model.atVector ((conjugate g).tangent c.tangent) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, derivative_X, orbit_coeff_point,
      Restricted.atVector_X]
    change _ = G.lieBasis.repr ((conjugate g).tangent c.tangent) i
    rw [← G.coordLift_apply, Hom.tangent_apply, tangent_apply]
  exact DFunLike.congr_fun he _

theorem derivative_identity (p : G.Q) : G.ε (c.orbit.derivative p) = c.derivative p := by
  have h := c.derivative_point 1 p
  rw [inv_one,Point.one_eval,Algebra.algebraMap_self_apply,conjugate_id] at h
  rw [h,c.derivative_atVector]
  rfl

variable [IsReduced A]

theorem cone_point (g : G.Point K) (p : G.Cone) :
    g⁻¹.eval (c.orbit.coneVelocity p) = c.coneVelocity (actN g p) := by
  obtain ⟨x,rfl⟩ := G.polyD.restrict_surjective p
  rw [coneVelocity_restrict,actN,Hom.pullN_restrict,coneVelocity_restrict,
    ← c.derivative_identity,c.derivative_conjugate]
  have h := G.regular_left (c.orbit.derivative x) g 1
  rw [G.regular_one,mul_one] at h
  exact h.symm

variable (W : Weights K (G.Point K) Λ)

/-- Polynomial vanishing on the Borel orbit implies vanishing on
the entire reduced restricted nullcone. -/
def DenseBorel (v : G.lie) : Prop :=
  ∀ p : G.Q, (∀ u ∈ W.upper, ∀ t ∈ W.torus,
    G.model.atVector ((conjugate (t*u)).tangent v) p = 0) → p ∈ G.polyD.equations.radical

/-- The torus elements fixing the original velocity. -/
def stabilizer (v : G.lie) : Set (G.Point K) :=
  {t | t ∈ W.torus ∧ (conjugate t).tangent v = v}

variable {c W}

theorem DenseBorel.detect (h : DenseBorel W c.tangent) (p : G.Cone)
    (hz : ∀ u ∈ W.upper, ∀ t ∈ W.torus,
      G.regular (c.orbit.coneVelocity p) (u⁻¹*t⁻¹) = 0) : p = 0 := by
  obtain ⟨x,rfl⟩ := G.polyD.restrict_surjective p
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply h
  intro u hu t ht
  rw [← c.derivative_point,mul_inv_rev]
  exact hz u hu t ht

theorem DenseBorel.dominant (h : DenseBorel W c.tangent) :
    Function.Injective c.orbit.coneVelocity := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  exact h.detect p fun _ _ _ _ => by rw [hp,map_zero]; rfl

variable (ht : c.tangent ≠ 0)

theorem DenseBorel.test (h : DenseBorel W c.tangent) (x : G.polyD.H)
    (hx : ∀ u ∈ W.upper, ∀ t ∈ W.torus, G.regular (c.orbit.polyEv x) (u⁻¹*t⁻¹) = 0) :
    c.orbit.polyEv x = 0 := by
  have ha := h.detect (G.polyD.eval x)
  change c.orbit.coneVelocity (G.polyD.eval x) = 0
  exact (congrArg c.orbit.coneVelocity (ha hx)).trans (map_zero _)

theorem DenseBorel.zero (h : DenseBorel W c.tangent) (y : Puncture G.polyD)
    (hz : ∀ u ∈ W.upper, ∀ t ∈ W.torus, G.regular (c.evSections ht y) (u⁻¹*t⁻¹) = 0) :
    c.evSections ht y = 0 := by
  let S (a : A) := ∀ u ∈ W.upper, ∀ t ∈ W.torus, G.regular a (u⁻¹*t⁻¹) = 0
  unfold evSections at hz ⊢
  refine SectionPull.zero_of_test (K := K) (A := A) (R := G.polyD.H) (ι := G.Index)
    _ _ _ S ?_ ?_ _ hz
  · intro a ha b u hu t ht'
    rw [map_mul,Pi.mul_apply,ha u hu t ht',zero_mul]
  · intro x hx
    exact h.test x hx

theorem DenseBorel.sections (h : DenseBorel W c.tangent) :
    BorelDense W (c.sectionImage ht) := by
  rintro a ⟨y,he⟩ hz
  change c.evSections ht y = a at he
  rw [← he] at hz ⊢
  exact h.zero ht y hz

theorem stabilizer_polyEv {t : G.Point K} (h : t ∈ stabilizer W c.tangent) (x : G.polyD.H) :
    t⁻¹.eval (c.orbit.polyEv x) = G.ε (c.orbit.polyEv x) := by
  obtain ⟨p,rfl⟩ := G.polyD.cls_surjective x
  rw [polyEv_cls,derivative_point,h.2,derivative_identity,c.derivative_atVector]

theorem stabilizer_value {t : G.Point K} (h : t ∈ stabilizer W c.tangent)
    (y : Puncture G.polyD) : t⁻¹.eval (c.evSections ht y) = G.ε (c.evSections ht y) := by
  unfold evSections
  refine SectionPull.point_eq (K := K) (A := A) (R := G.polyD.H) (ι := G.Index)
    _ _ _ t⁻¹.eval G.ε ?_ _
  intro x
  exact stabilizer_polyEv h x

theorem stabilizer_le : stabilizer W c.tangent ⊆ baseTorus W (c.sectionImage ht) := by
  intro t h
  refine ⟨h.1,?_⟩
  rintro a ⟨y,he⟩
  change c.evSections ht y = a at he
  rw [← he]
  exact stabilizer_value ht h y

end
end CharTwo.AffineGroup.Arc
