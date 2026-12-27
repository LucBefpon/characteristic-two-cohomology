import CharTwo.CascadeVector
import CharTwo.VertexRightFields

/-!
# The second coefficient on a conjugation line

If a is fixed by inversion, the two pure quadratic terms in the
conjugation expansion agree. The mixed term vanishes when the right
root derivative of a is zero. In characteristic two, the square root of
a on a family of involutions therefore has zero root derivative.
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Cartier
open CharTwo.Local.Jet CharTwo.Symbol.Jets Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {α : F.P}

theorem second_mul (x y : G.Point K[X]) :
    (x*y).pathTerm 2 = x.pathTerm 0 * y.pathTerm 2 +
      (x.pathTerm 1 * y.pathTerm 1 + x.pathTerm 2 * y.pathTerm 0) := by
  rw [Point.pathTerm,map_mul,Point.mul_lin,conv_second]
  rfl

theorem first_mul (x y : G.Point K[X]) :
    (x*y).pathTerm 1 = x.pathTerm 0 * y.pathTerm 1 + x.pathTerm 1 * y.pathTerm 0 := by
  rw [Point.pathTerm,map_mul,Point.mul_lin,conv_first]
  rfl

theorem const_term (y : G.Point K) :
    (base K[X] y).pathTerm 0 = G.pointDual y ∧ (base K[X] y).pathTerm 1 = 0 ∧
      (base K[X] y).pathTerm 2 = 0 := by
  have he (i : Fin 3) (a : A) :
      ((base K[X] y).pathTerm i).lin a = if (i : ℕ) = 0 then y.eval a else 0 := by
    rw [Point.pathTerm_apply]
    exact coeff_C
  refine ⟨Dual.ext (fun a => ?_),Dual.ext (fun a => ?_),Dual.ext (fun a => ?_)⟩
  · rw [he,ite_eq_left (by decide)];rfl
  · rw [he,ite_eq_right (by decide)];rfl
  · rw [he,ite_eq_right (by decide)];rfl

variable [CharP K 2] [Infinite K]

omit [Infinite K] in
theorem coeff_square (f : K[X]) : (f^2).coeff 2 = (f.coeff 1)^2 := by
  have he := component_mul_two (cut K 3 f) (cut K 3 f)
  rw [← map_mul,component_cut,component_cut,component_cut,component_cut] at he
  change (f*f).coeff 2 = f.coeff 0 * f.coeff 2 +
    (f.coeff 1 * f.coeff 1 + f.coeff 2 * f.coeff 0) at he
  rw [pow_two,he,mul_comm (f.coeff 2),add_left_comm,CharTwo.add_self_eq_zero,add_zero,pow_two]

theorem conjugate_second (q : F.Parameter α) {a : A} (ha : G.σ a = a)
    (hD : field G q.vector a = 0) {y : G.Point K} (hy : y⁻¹ = y) :
    ((q.path * (base K[X] y * q.path)).eval a).coeff 2 = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := const_term y
  have hq : q.path.pathTerm 0 = 1 := Point.pathTerm_zero (by rw [q.path_at,q.zero])
  have hq1 : q.path.pathTerm 1 = q.vector.val := by
    ext b
    rw [Point.pathTerm_apply,q.vector_apply]
    rfl
  have he : (base K[X] y * q.path).eval a = (q.path * base K[X] y).eval a := by
    apply Polynomial.funext
    intro t
    have hb : Point.specializeAt t (base K[X] y) = y := extend_base _ _
    rw [← Point.specializeAt_eval,← Point.specializeAt_eval,map_mul,map_mul,hb,q.path_at]
    calc
      _ = ((y * q.u t)⁻¹).eval a := by rw [Point.inv_eval,ha]
      _ = _ := by rw [mul_inv_rev,q.involution,hy]
  have hright : ((base K[X] y * q.path).pathTerm 2).lin a =
      (q.path.pathTerm 2 * G.pointDual y).lin a := by
    rw [Point.pathTerm_apply,he,← Point.pathTerm_apply,second_mul,h₀,h₁,h₂,
      mul_zero,mul_zero,zero_add,zero_add]
  have hm : (q.vector.val * (G.pointDual y * q.vector.val)).lin a = 0 := by
    rw [← mul_assoc,G.dual_left]
    exact (congrArg (q.vector.val * G.pointDual y).lin hD).trans (map_zero _)
  refine (Point.pathTerm_apply (q.path * (base K[X] y * q.path)) 2 a).symm.trans ?_
  have hc : (base K[X] y * q.path).pathTerm 0 = G.pointDual y := by
    rw [Point.pathTerm,map_mul,Point.mul_lin,conv_const]
    change (base K[X] y).pathTerm 0 * q.path.pathTerm 0 = _
    rw [h₀,hq,mul_one]
  rw [second_mul,hq,one_mul,hc,first_mul,h₀,h₁,zero_mul,add_zero,hq1,Dual.lin_add,
    LinearMap.add_apply,Dual.lin_add,LinearMap.add_apply,hm,zero_add,hright,
    CharTwo.add_self_eq_zero]

/-- A square root on the inverted orbit map. -/
def RootValue (n : G.Point K) (a v : A) : Prop :=
  ∀ g : G.Point K, (g.eval v)^2 = (g⁻¹ * n * g).eval a

theorem RootValue.derivative {n : G.Point K} {a v : A} (h : RootValue n a v)
    (sep : G.separating) (hn : n⁻¹ = n) (ha : G.σ a = a)
    (q : F.Parameter α) (hD : field G q.vector a = 0) : field G q.vector v = 0 := by
  apply sep
  intro g
  let y := g⁻¹*n*g
  have hy : y⁻¹ = y := by unfold y;rw [mul_inv_rev,mul_inv_rev,inv_inv,hn,mul_assoc]
  have he : q.path.eval (G.regularL g⁻¹ v) ^ 2 = (q.path * (base K[X] y * q.path)).eval a := by
    apply Polynomial.funext
    intro t
    have hb : Point.specializeAt t (base K[X] y) = y := extend_base _ _
    rw [eval_pow,← Point.specializeAt_eval,← Point.specializeAt_eval,map_mul,map_mul,
      hb,q.path_at,← G.regular_apply,G.regular_left,inv_inv,G.regular_apply,h,mul_inv_rev,
      q.involution]
    simp only [y,mul_assoc]
  rw [map_zero,← G.regular_apply,value sep,q.vector_apply]
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [← coeff_square,he,conjugate_second q ha hD hy]

end
end PhaseTwo.Trace
