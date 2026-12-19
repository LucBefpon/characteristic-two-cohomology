import CharTwo.BarNerveDegreeAction
import CharTwo.BarNerveScalarChain

/-!
# The individual cochain and cohomology groups under extension of scalars
We use the projections on the full complex and its quotient to prove
a base-change isomorphism for the ordinary quotient in every degree.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_dist finiteAug

open Bar.Nerve.Degree
variable {n m : ℕ}
set_option maxHeartbeats 650000

theorem scalarNervePower_incl (a : Power K G.First n) :
    G.scalarNerve L (Bar.Nerve.Regular.incl G.firstGroup n a) =
      Bar.Nerve.Regular.incl (G.extendField L).firstGroup n (G.scalarNervePower L n a) := by
  have h := incl_coeff (G.scalarNerve_degree L (incl_degree a))
  rw [← scalarNervePower_coeff, Bar.Nerve.Regular.incl_same] at h
  exact h.symm

theorem scalarNervePower_d (a : Power K G.First n) :
    G.scalarNervePower L (n+1) (coboundary G.firstGroup n a) =
      coboundary (G.extendField L).firstGroup n (G.scalarNervePower L n a) := by
  apply incl_injective (G.extendField L).firstGroup (n+1)
  rw [← scalarNervePower_incl, incl_coboundary, incl_coboundary, ← scalarNervePower_incl]
  exact G.scalarNerve_d L _

theorem extendNervePower_d (x : L ⊗[K] Power K G.First n) :
    G.extendNervePower L (n+1) ((coboundary G.firstGroup n).baseChange L x) =
      coboundary (G.extendField L).firstGroup n (G.extendNervePower L n x) := by
  have e (m : ℕ) (c : L) (a : Power K G.First m) :
      G.extendNervePower L m (c ⊗ₜ[K] a) = c • G.scalarNervePower L m a := by
    rw [← Scalar.smul_one L, map_smul]
    rfl
  induction x using TensorProduct.inductionOn with
  | tmul c a => rw [LinearMap.baseChange_tmul, e, e, map_smul, scalarNervePower_d]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem scalarNervePower_projection (a : Power K G.First n) :
    G.scalarNervePower L n (projection G.firstGroup n a) =
      projection (G.extendField L).firstGroup n (G.scalarNervePower L n a) := by
  apply incl_injective (G.extendField L).firstGroup n
  rw [← scalarNervePower_incl, incl_projection, incl_projection, ← scalarNervePower_incl]
  exact G.scalarNerve_normalize L _

theorem scalarNervePower_blocks (a : Power K G.First n) (b : Power K G.First m) :
    G.scalarNervePower L (n+m) (blocks G.firstGroup a b) =
      blocks (G.extendField L).firstGroup (G.scalarNervePower L n a) (G.scalarNervePower L m b) := by
  apply incl_injective (G.extendField L).firstGroup (n+m)
  rw [← scalarNervePower_incl, incl_blocks, incl_blocks, ← scalarNervePower_incl,
    ← scalarNervePower_incl, map_mul]

def scalarClosed (z : closed G.firstGroup n) : closed (G.extendField L).firstGroup n :=
  ⟨G.scalarNervePower L n z.val, LinearMap.mem_ker.mpr (by
    rw [← scalarNervePower_d, show coboundary G.firstGroup n z.val = 0 from z.prop, map_zero])⟩

theorem scalarClosed_cycle (z : closed G.firstGroup n) :
    G.scalarNerveCycles L (cycle G.firstGroup n z) =
      cycle (G.extendField L).firstGroup n (G.scalarClosed L z) :=
  Subtype.ext (G.scalarNervePower_incl L z.val)

theorem firstComponent_mem (n : ℕ) (x : G.FirstRegularH) : G.firstComponent n x ∈ G.firstDegree n := by
  rw [← regularBar_grade, firstComponent_bar]
  exact Bar.component_mem _ _ _ _

theorem firstComponent_same {x : G.FirstRegularH} (h : x ∈ G.firstDegree n) : G.firstComponent n x = x := by
  apply G.regularBar.injective
  rw [firstComponent_bar, Bar.component_same (G.regularBar_grade.mpr h)]

def toNerveH (n : ℕ) : G.FirstRegularH →ₗ[K] G.NerveH n :=
  (gradeEquiv G.firstGroup n).symm.toLinearMap.comp
    ((G.firstComponent n).codRestrict (G.firstDegree n) (G.firstComponent_mem n))

theorem toNerveH_total (n : ℕ) (x : G.FirstRegularH) :
    total G.firstGroup n (G.toNerveH n x) = G.firstComponent n x :=
  congrArg Subtype.val ((gradeEquiv G.firstGroup n).apply_symm_apply _)

theorem toNerveH_retract (x : G.NerveH n) : G.toNerveH n (total G.firstGroup n x) = x := by
  apply total_injective G.firstGroup n
  rw [toNerveH_total]
  exact G.firstComponent_same (total_mem x)

omit [CharP L 2] in
theorem toNerveH_base_retract (x : L ⊗[K] G.NerveH n) :
    (G.toNerveH n).baseChange L ((total G.firstGroup n).baseChange L x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c a => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, toNerveH_retract]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem total_toNerveH_base (n : ℕ) (x : L ⊗[K] G.FirstRegularH) :
    G.extendRegularH L ((total G.firstGroup n).baseChange L ((G.toNerveH n).baseChange L x)) =
      (G.extendField L).firstComponent n (G.extendRegularH L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, toNerveH_total, extendRegularH_tmul,
      extendRegularH_tmul, map_smul, scalarRegularH_component]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem extendNerveH_mem (x : L ⊗[K] G.NerveH n) :
    G.extendRegularH L ((total G.firstGroup n).baseChange L x) ∈ (G.extendField L).firstDegree n := by
  have h := G.total_toNerveH_base L n ((total G.firstGroup n).baseChange L x)
  rw [toNerveH_base_retract] at h
  exact h.symm ▸ (G.extendField L).firstComponent_mem n _

def extendNerveH (n : ℕ) : L ⊗[K] G.NerveH n ≃ₗ[L] (G.extendField L).NerveH n where
  toFun x := (G.extendField L).toNerveH n (G.extendRegularH L ((total G.firstGroup n).baseChange L x))
  invFun y := (G.toNerveH n).baseChange L
    ((G.extendRegularH L).symm (total (G.extendField L).firstGroup n y))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, RingHom.id_apply]
  left_inv x := by
    dsimp only
    rw [toNerveH_total, (G.extendField L).firstComponent_same (G.extendNerveH_mem L x),
      AlgEquiv.symm_apply_apply, toNerveH_base_retract]
  right_inv y := by
    dsimp only
    rw [total_toNerveH_base, AlgEquiv.apply_symm_apply,
      (G.extendField L).firstComponent_same (total_mem y), toNerveH_retract]

theorem extendNerveH_total (x : L ⊗[K] G.NerveH n) :
    total (G.extendField L).firstGroup n (G.extendNerveH L n x) =
      G.extendRegularH L ((total G.firstGroup n).baseChange L x) :=
  ((G.extendField L).toNerveH_total _ _).trans
    ((G.extendField L).firstComponent_same (G.extendNerveH_mem L x))

theorem extendNerveH_class (z : closed G.firstGroup n) (c : L) :
    G.extendNerveH L n (c ⊗ₜ[K] classMap G.firstGroup n z) =
      c • classMap (G.extendField L).firstGroup n (G.scalarClosed L z) := by
  apply total_injective (G.extendField L).firstGroup n
  rw [extendNerveH_total, LinearMap.baseChange_tmul, total_class, extendRegularH_tmul,
    map_smul, total_class]
  exact congrArg (c • ·) ((G.scalarRegularH_class L _).trans
    (congrArg (G.extendField L).firstClass (G.scalarClosed_cycle L z)))


end
end CharTwo.AffineGroup
