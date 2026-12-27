import CharTwo.BarNerveFamilyMatrix
import CharTwo.BarGroupResolution

/-!
# The actual conjugation action on the first kernel
This computes the group arguments even over nonreduced test rings.
There is no smoothness or reductivity hypothesis.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

theorem nerveInclusion_injective (R : Type) [CommRing R] [Algebra K R] :
    Function.Injective (G.firstInclusion.point (R := R)) := by
  intro x y h
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨c,rfl⟩ := G.π_surjective a
  exact congrArg (fun t : G.Point R => t.eval c) h

/-- Conjugation of a first-kernel point, with the convention appropriate
for the left action on its coordinate functions. -/
def nerveConjugate (g : G.Point R) (x : G.firstGroup.Point R) : G.firstGroup.Point R :=
  specialize G.barFirstMap g.eval x

theorem nerveConjugate_inclusion (g : G.Point R) (x : G.firstGroup.Point R) :
    G.firstInclusion.point (G.nerveConjugate g x) =
      g⁻¹ * G.firstInclusion.point x * g := by
  apply Point.ext
  change (G.firstInclusion.point (G.nerveConjugate g x)).eval =
    (g⁻¹ * ⟨(G.firstInclusion.point x).eval⟩ * g).eval
  rw [← G.conjugation_point]
  apply AlgHom.ext
  intro a
  rw [AlgebraAction.point_def]
  change productMap x.eval g.eval
    (Algebra.TensorProduct.map G.π (AlgHom.id K A) (G.conjugation.ρ a)) =
      productMap (x.eval.comp G.π) g.eval (G.conjugation.ρ a)
  generalize G.conjugation.ρ a = t
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, productMap_apply_tmul, productMap_apply_tmul]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

@[simp] theorem nerveConjugate_one (g : G.Point R) : G.nerveConjugate g 1 = 1 := by
  apply G.nerveInclusion_injective R
  rw [nerveConjugate_inclusion, map_one, mul_one, inv_mul_cancel]

@[simp] theorem nerveConjugate_mul (g : G.Point R) (x y : G.firstGroup.Point R) :
    G.nerveConjugate g (x*y) = G.nerveConjugate g x * G.nerveConjugate g y := by
  apply G.nerveInclusion_injective R
  simp [nerveConjugate_inclusion, mul_assoc]

theorem nerveConjugate_natural (g : G.Point R) (x : G.firstGroup.Point R) (r : R →ₐ[K] S) :
    Point.extend r (G.nerveConjugate g x) =
      G.nerveConjugate (Point.extend r g) (Point.extend r x) :=
  specialize_natural G.barFirstMap g.eval x r

@[simp] theorem nerveConjugate_id (x : G.firstGroup.Point R) :
    G.nerveConjugate (1 : G.Point R) x = x := by
  apply G.nerveInclusion_injective R
  simp [nerveConjugate_inclusion]

theorem nerveConjugate_comp (g h : G.Point R) (x : G.firstGroup.Point R) :
    G.nerveConjugate (g*h) x = G.nerveConjugate h (G.nerveConjugate g x) := by
  apply G.nerveInclusion_injective R
  simp only [nerveConjugate_inclusion, mul_inv_rev, mul_assoc]

theorem nerveConjugate_field (g : G.Point K) (x : G.firstGroup.Point R) :
    G.nerveConjugate (base R g) x = (conjugate g).first.point x := by
  apply G.nerveInclusion_injective R
  rw [nerveConjugate_inclusion, ← conjugate_point]
  rfl

theorem nerve_over_one (g : G.Point R) :
    over G.barFirstMap g.eval (1 : G.firstGroup.Point S) = 1 := by
  rw [over, map_one]
  exact G.nerveConjugate_one (Point.extend (includeLeft : R →ₐ[K] R ⊗[K] S) g)

variable [Algebra.FiniteType K A] {β : Type} [Fintype β] (b : Module.Basis β K G.Aug)
attribute [local instance] finite_first

theorem nerve_matrix (g : G.Point R) :
    MatrixMatch (G := G.firstGroup) G.barFirstMap g.eval b (G.barTestMatrix b g) := by
  intro x a
  obtain ⟨a,rfl⟩ := G.π_surjective a
  rw [barFirstMap_π, slice_map]
  change g.eval (G.barAdj x a) = _
  rw [G.barMatrix_expand b, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_mul, g.eval.commutes]
    rfl

/-- The transformed function on the first kernel power with parameter g. -/
def nerveCoeff (g : G.Point R) (f : Bar.Nerve.Regular G.firstGroup) (n : ℕ) :
    R ⊗[K] Power K G.First n :=
  familyCoeff G.barFirstMap g.eval f n

omit [Algebra.FiniteType K A] in
theorem nerveCoeff_eval (g : G.Point R) (f : Bar.Nerve.Regular G.firstGroup) (r : R →ₐ[K] S)
    (l : List (G.firstGroup.Point S)) :
    productMap r (atList l) (G.nerveCoeff g f l.length) =
      f.eval (l.map (G.nerveConjugate (Point.extend r g))) :=
  familyCoeff_eval G.barFirstMap g.eval f r l

theorem nerveCoeff_slice (g : G.Point R) (u : R →ₗ[K] K) (z : Bar.Cochain K G.Aug)
    (n : ℕ) :
    slice u (G.nerveCoeff g (realizeBar G.firstGroup z) n) =
      (realizeBar G.firstGroup (Bar.Relative.pull b (G.barTestMatrix b g) u z)).coeff n :=
  slice_familyCoeff G.barFirstMap g.eval b _ (G.nerve_matrix b g) (G.nerve_over_one g) u z n

theorem nerveCoeff_cycle (g : G.Point R) (u : R →ₗ[K] K) (z : Bar.cycles K G.Aug)
    (n : ℕ) :
    slice u (G.nerveCoeff g (realizeBar G.firstGroup z.val) n) =
      (realizeBar G.firstGroup (G.barTestCycle b g u z).val).coeff n :=
  G.nerveCoeff_slice b g u z.val n


end
end CharTwo.AffineGroup
