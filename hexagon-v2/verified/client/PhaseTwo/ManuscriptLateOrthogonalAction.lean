import PhaseTwo.ManuscriptLateOrthogonalDiagonal
import PhaseTwo.SpanLog

/-! # Theorem 12.6, defect of the split quadratic form

For either classical series, a symplectic action with the vector
weights suffices. The quadratic defect on each column has zero
differential, giving the extra square coordinate in the odd case.
-/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} [CharP K 2]

theorem quad_vec (a : Slot n) : quad (vec R a) = 0 := by
  unfold quad half
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : e i = a
  · subst a
    simp [vec,e,f]
  simp [vec,Pi.single_apply,h]

theorem quad_map (p : R →+* S) (x : Space n R) : p (quad x) = quad (p ∘ x) := by
  simp [quad,half]

def defect (T : Operator n K) (x : Space n K) := quad (T x) + quad x

theorem defect_expand (T : Operator n K) (hp : ∀ x y, polar (T x) (T y) = polar x y)
    (x : Space n K) : defect T x = ∑ i, (x i)^2 * quad (T (vec K i)) := by
  have ha (u v : Space n K) : defect T (u+v) = defect T u + defect T v := by
    unfold defect
    rw [map_add,quad_add,quad_add,hp,add_add_add_comm _ (polar u v) _ (polar u v),
      CharTwo.add_self_eq_zero,add_zero,add_add_add_comm]
  have hh (s : Finset (Slot n)) :
      defect T (∑ i ∈ s, x i • vec K i) = ∑ i ∈ s, (x i)^2 * quad (T (vec K i)) := by
    induction s using Finset.induction_on with
    | empty => simp [defect,quad,half]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,ha,ih,Finset.sum_insert hi]
      congr 1
      rw [defect,map_smul,quad_smul,quad_smul,quad_vec,mul_zero,add_zero]
  simpa only [sum_vec] using hh Finset.univ

structure Model (G : AffineGroup K A) (n : ℕ) where
  op : G.Point K → Operator n K
  one : ∀ x, op 1 x = x
  mul : ∀ g h x, op (g*h) x = op g (op h x)
  symplectic : ∀ g x y, polar (op g x) (op g y) = polar x y
  mat : Form n A
  matrix : ∀ g a b, g.eval (mat a b) = op g (vec K a) b

namespace Model
variable (M : Model G n)

def defectColumn (a : Slot n) : A := quad (M.mat a)

omit [CharP K 2] in
theorem defect_eval (g : G.Point K) (a : Slot n) :
    g.eval (M.defectColumn a) = quad (M.op g (vec K a)) := by
  exact (quad_map g.eval.toRingHom _).trans (congrArg quad (funext (M.matrix g a)))

omit [CharP K 2] in
theorem defect_one (a : Slot n) : G.ε (M.defectColumn a) = 0 := by
  change (1 : G.Point K).eval _ = _
  rw [M.defect_eval,M.one,quad_vec]

theorem defect_apply (g : G.Point K) (x : Space n K) :
    quad (M.op g x) = quad x + ∑ i, (x i)^2 * g.eval (M.defectColumn i) := by
  simp only [M.defect_eval]
  rw [← defect_expand _ (M.symplectic g),defect,add_comm (quad (M.op g x)),← add_assoc,
    CharTwo.add_self_eq_zero,zero_add]

theorem shift (g : G.Point K) (w : Space n K)
    (h : ∀ i, g.eval (M.defectColumn i) = (w i)^2) (x : Space n K) :
    quad (M.op g x) = quad x + (dot w x)^2 := by
  rw [M.defect_apply]
  congr 1
  unfold dot
  have hh (s : Finset (Slot n)) :
      ∑ i ∈ s, (x i)^2 * g.eval (M.defectColumn i) = (∑ i ∈ s, w i * x i)^2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,ih,CharTwo.add_sq,mul_pow,h,mul_comm ((x i)^2)]
  exact hh _

variable [Algebra.FiniteType K A] [IsAlgClosed K]

theorem translate (red : G.Reductive) (g : G.Point K) (a : Slot n) :
    G.regularL g⁻¹ (M.defectColumn a) = M.defectColumn a +
      ∑ i, g.eval (M.defectColumn i) • ((M.mat a i)^2) := by
  apply G.separating_of_smooth red.smooth
  intro h
  rw [← G.regular_apply,G.regular_left,G.regular_apply,inv_inv,
    M.defect_eval,M.mul,M.defect_apply g]
  simp only [map_add,map_sum,map_smul,map_pow,M.matrix,M.defect_eval,smul_eq_mul]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

end Model
end
end PhaseTwo.ManuscriptLate.Orthogonal
