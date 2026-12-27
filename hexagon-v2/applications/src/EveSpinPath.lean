import EveSpinNormalize
import CharTwo.SectionScaling

/-! In the tautological representation, a degree k coefficient along a root
parameter shifts the weight by k times that root. This controls the possible
quadratic term of the short root in characteristic two. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity
variable [IsAlgClosed K] {a : J.P} {u : Fin n → J.P} {i j : Index n alt}
open Polynomial

def R (π : G.Hom (special K n alt)) (g : G.Point K) := toMatrix (π.point g)

omit [IsAlgClosed K] in
theorem R_mul (π : G.Hom (special K n alt)) (g h : G.Point K) :
    R π (g*h) = R π g * R π h := by rw [R,R,R,map_mul,map_mul]

omit [IsAlgClosed K] in
theorem R_one (π : G.Hom (special K n alt)) : R π 1 = 1 := by rw [R,map_one,map_one]

def coeffPath (π : G.Hom (special K n alt)) (p : J.Parameter a) (i j : Index n alt) :=
  p.path.eval (π.pull ((SpinComparison.natural K n alt).entry (basis K n alt) i j))

theorem eval_coeffPath (π : G.Hom (special K n alt)) (p : J.Parameter a)
    (i j : Index n alt) (t : K) :
    (coeffPath π p i j).eval t = R π (p.u t) i j := by
  rw [coeffPath,← Point.specializeAt_eval,p.path_at,R,← natural_point]
  rfl

theorem first_coeffPath (π : G.Hom (special K n alt)) (p : J.Parameter a)
    (i j : Index n alt) : (coeffPath π p i j).coeff 1 = project π p.vector i j := by
  rw [coeffPath,← Parameter.vector_apply]
  rfl

theorem Slots.coeff_shift (h : Slots π J.T o u) (p : J.Parameter a) {k : ℕ}
    (hk : (coeffPath π p i j).coeff k ≠ 0) :
    row o u i = (k : ℤ) • a + row o u j := by
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  let z := (character a t).val
  let f := coeffPath π p i j
  have eq : C (character (row o u i) t).val * f =
      f.comp (C z * X) * C (character (row o u j) t).val := by
    apply Polynomial.funext
    intro s
    have he : J.T.τ t * p.u s = p.u (z*s) * J.T.τ t := by
      unfold z
      rw [← p.scales,mul_assoc _ _ (J.T.τ t),inv_mul_cancel,mul_one]
    have he' := congrArg (R π) he
    rw [R_mul,R_mul,show R π (J.T.τ t) = _ from h.diag t] at he'
    unfold f
    rw [eval_mul,eval_mul,eval_comp,eval_C,eval_C,eval_mul,eval_C,eval_X,
      eval_coeffPath,eval_coeffPath]
    simpa only [Matrix.diagonal_mul,Matrix.mul_diagonal] using
      congrArg (fun M => M i j) he'
  have ee := congrArg (fun f : K[X] => f.coeff k) eq
  rw [coeff_C_mul,coeff_mul_C,Arc.coeff_comp_mul,mul_right_comm] at ee
  apply ht
  rw [character_add,character_smul,zpow_natCast]
  apply Units.ext
  rw [Units.val_mul,Units.val_pow_eq_pow_val]
  exact mul_right_cancel₀ hk ee

def level (o : Bool) (u : Fin n → CharTwo.Lattice m) (y : CharTwo.Lattice m)
    (j : Index n alt) : ℤ := pair (row o u j) y

theorem Slots.coeff_level (h : Slots π J.T o u) (p : J.Parameter a) (y : J.Y)
    {k : ℕ} (hk : (coeffPath π p i j).coeff k ≠ 0) :
    level o u y i = (k : ℤ) * pair a y + level o u y j := by
  unfold level
  rw [h.coeff_shift p hk,add_pair,smul_pair]

theorem Slots.constant_entry (h : Slots π J.T o u) (p : J.Parameter a) (y : J.Y)
    (hn : ∀ k : ℕ, 1 ≤ k → level o u y i ≠ (k : ℤ) * pair a y + level o u y j) :
    R π (p.u 1) i j = (1 : End n alt K) i j := by
  have e : coeffPath π p i j = C ((coeffPath π p i j).eval 0) := by
    ext k
    cases k with
    | zero => rw [coeff_C_zero,coeff_zero_eq_eval_zero]
    | succ k =>
      rw [coeff_C,ite_eq_right (by omega)]
      by_contra hc
      exact hn _ (by omega) (h.coeff_level p y hc)
  rw [← eval_coeffPath,e,eval_C,eval_coeffPath,p.zero,R_one]

theorem Slots.linear_entry (h : Slots π J.T o u) (p : J.Parameter a) (y : J.Y)
    (hn : ∀ k : ℕ, 2 ≤ k → level o u y i ≠ (k : ℤ) * pair a y + level o u y j) :
    R π (p.u 1) i j = (1 : End n alt K) i j + project π p.vector i j := by
  have e : coeffPath π p i j = C ((coeffPath π p i j).eval 0) +
      C ((coeffPath π p i j).coeff 1) * X := by
    ext k
    rw [coeff_add,coeff_C_mul]
    rcases k with _|_|k
    · simp [coeff_zero_eq_eval_zero]
    · simp
    rw [coeff_C,coeff_X,ite_eq_right (by omega),ite_eq_right (by omega),mul_zero,add_zero]
    by_contra hc
    exact hn _ (by omega) (h.coeff_level p y hc)
  rw [← eval_coeffPath,e,eval_add,eval_mul,eval_C,eval_C,eval_X,mul_one,
    eval_coeffPath,p.zero,R_one,first_coeffPath]

theorem Slots.reflection_level (h : Slots π J.T o u) (p : d.Root a) (ha : a ∈ d.roots)
    (hne : R π p.n i j ≠ 0) :
    level o u (d.coroot a) i = -level o u (d.coroot a) j := by
  have hr : row o u i = d.rootReflection a (row o u j) := by
    by_contra hn
    obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
    obtain ⟨s,hs,hc⟩ := p.implements t
    have he : J.T.τ t * p.n = p.n * J.T.τ s := by
      rw [← hs,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
    have he' := congrArg (R π) he
    rw [R_mul,R_mul,show R π (J.T.τ t) = _ from h.diag t,
      show R π (J.T.τ s) = _ from h.diag s] at he'
    have eq := congrArg (fun M => M i j) he'
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (R π p.n i j)] at eq
    apply ht
    rw [hc]
    exact Units.ext (mul_right_cancel₀ hne eq)
  rw [level,hr,d.reflection_apply,sub_pair,smul_pair,(d.reflection a ha).1,level]
  omega

#print axioms Slots.coeff_shift
#print axioms Slots.constant_entry
#print axioms Slots.linear_entry
#print axioms Slots.reflection_level
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
