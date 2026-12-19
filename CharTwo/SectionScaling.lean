import CharTwo.CascadePath
import CharTwo.SectionPeaks
import CharTwo.HeightDegree

/-!
# The degree on punctured sections from the polynomial family

Surjectivity from the order-graded algebra rules out negative sections.
On a leading coefficient, torus conjugation is substitution of a
rescaled parameter. This computes the second grading without using
global cohomological detection or any vanishing at the vertex.
-/
namespace CharTwo.AffineGroup.Arc
open CharTwo.Lattice Symbol Vertex Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {c : G.Arc K}

theorem coeff_comp_mul (p : K[X]) (k : K) (q : ℕ) :
    (p.comp (C k * X)).coeff q = k^q * p.coeff q := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [add_comp,coeff_add,ha,hb,coeff_add,mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,pow_comp,C_comp,X_comp,mul_pow,← C_pow,
      ← mul_assoc,← C_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · next h => subst n;exact mul_comm _ _
    · exact (mul_zero _).symm

theorem Dilates.coeff [Infinite K] [CharP K 2] (di : c.Dilates d) (z : Kˣ) (q : ℕ) (x : G.T) :
    (F.T.τ (cocharacter d.η z))⁻¹.eval ((c.orbit.evaluate x).coeff q) =
      ((z : K)^2)^q * G.ε ((c.orbit.evaluate x).coeff q) := by
  obtain ⟨a,rfl⟩ := cls_surjective _ x
  let g := F.T.τ (cocharacter d.η z)
  have he : c.family ((conjugate g).pull a.val) =
      (c.family a.val).comp (C ((z : K)^2) * X) := by
    apply Polynomial.funext
    intro t
    rw [eval_comp,eval_mul,eval_C,eval_X,← c.specialize_eval,← c.specialize_eval]
    change ((conjugate g).point (c.specialize t)).eval a.val = _
    rw [conjugate_point]
    exact congrArg (fun u : G.Point K => u.eval a.val) (di z t)
  change g⁻¹.eval ((c.orbit.family a.val).coeff q) =
    ((z : K)^2)^q * G.ε ((c.orbit.family a.val).coeff q)
  rw [c.orbit_coeff_point,he,coeff_comp_mul,← c.orbit_at_identity]
  exact congrArg (((z : K)^2)^q * ·) (Polynomial.coeff_map G.ε.toRingHom q)

variable [CharP K 2] [Algebra.FiniteType K A] [IsDomain A]
  [IsReduced ↥(Puncture G.polyD)] (s : G.Smooth)
  (dom : Function.Injective c.orbit.coneVelocity)
  (sur : Function.Surjective (c.orbit.sectionMap s dom))

include sur in
theorem sections_nonnegative : NoNegative G.polyD := by
  intro q hq y hy
  rw [← hy.proj_self G.model.quadratic]
  clear hy
  obtain ⟨x,rfl⟩ := sur y
  induction x using gr_induction c.orbit.order with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | hom n a ha =>
    exact (c.orbit.lower_homogeneous s (c.orbit.threshold_detect dom) ha).proj_other
      G.model.quadratic (by omega)

variable [IsAlgClosed K] (ht : c.tangent ≠ 0)

include sur in
theorem evSections_scale (di : c.Dilates d) {q : ℕ} {y : Puncture G.polyD}
    (hy : SectionHom G.polyD q y) (z : Kˣ) :
    (F.T.τ (cocharacter d.η z))⁻¹.eval (c.evSections ht y) =
      ((z : K)^2)^q * G.ε (c.evSections ht y) := by
  rw [← hy.proj_self G.model.quadratic]
  clear hy
  obtain ⟨x,rfl⟩ := sur y
  induction x using gr_induction c.orbit.order with
  | zero => simp only [map_zero,mul_zero]
  | add x y hx hy => simp only [map_add,hx,hy,mul_add]
  | hom n a ha =>
    have hn : SectionHom G.polyD n (c.orbit.sectionMap s dom (term c.orbit.order n a ha)) :=
      c.orbit.lower_homogeneous s (c.orbit.threshold_detect dom) ha
    by_cases h : q = n
    · subst n
      rw [hn.proj_self,c.evSections_sectionMap]
      exact di.coeff z q a
    · rw [hn.proj_other _ (by omega),map_zero,map_zero,map_zero,mul_zero]

variable (X : G.AlgebraAction (Untwist K ↥(Puncture G.polyD)))
  (hx : ∀ g, X.act g = sectionPoints (G := G) g)

include sur hx in
theorem sections_scaled (di : c.Dilates d) (hn : NoNegative G.polyD) :
    d.ScaledGrading X (G.ε.comp (c.sectionRoot ht s))
      (sectionGrading G.model.quadratic hn).untwist := by
  constructor
  · intro q g x hy
    rw [hx]
    exact actSections_graded g (x := Untwist.val x) hy
  intro n x hy z
  let g := F.T.τ (cocharacter d.η z)
  have he : G.ε (G.regularL g (c.sectionRoot ht s x)) = g⁻¹.eval (c.sectionRoot ht s x) := by
    rw [← G.regular_one, G.regular_left, mul_one, G.regular_apply]
  apply frobenius_inj K 2
  change G.ε (c.sectionRoot ht s (X.act g x)) ^ 2 = ((z : K)^n * G.ε (c.sectionRoot ht s x)) ^ 2
  rw [sectionRoot_act s X hx,he,mul_pow,← map_pow g⁻¹.eval,← map_pow G.ε,c.sectionRoot_sq,
    ← pow_mul,Nat.mul_comm,pow_mul]
  exact evSections_scale s dom sur ht di (q := n) (y := Untwist.val x) hy z

end
end CharTwo.AffineGroup.Arc
