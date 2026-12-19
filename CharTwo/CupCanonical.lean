import CharTwo.CanonicalAction
import CharTwo.GradedActions

/-!
# The graded canonical-module statement for first-kernel cup cohomology

Internal integers are in cohomological units. A generator of degree D
multiplies the i-th piece of the ring onto degree i+D of the canonical
module. The group acts through the actual conjugation action on the
local cohomology of the ring, independently of a presentation.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false

namespace Canonical
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {U : IndexedAlgebra K R ℤ} {D : ℕ} {p : ℤ}

/-- Multiplication into the indicated degree is linear in the multiplier. -/
def generatorMap (w : Omega U D p) (i : ℤ) : U.space i →ₗ[K] Omega U D (i+p) where
  toFun a := omegaMul a w
  map_add' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := cls_surjective U D _ x
    change omegaMul (a+b) w _ = omegaMul a w _ + omegaMul b w _
    have he : i + -(i+p) = -p := by omega
    have eq : cycleMul D (a+b) he x = cycleMul D a he x + cycleMul D b he x :=
      Subtype.ext (add_smul _ _ _)
    rw [omegaMul_cls, omegaMul_cls, omegaMul_cls, eq, map_add, map_add]
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := cls_surjective U D _ x
    change omegaMul (c • a) w _ = c • omegaMul a w _
    have he : i + -(i+p) = -p := by omega
    have eq : cycleMul D (c • a) he x = c • cycleMul D a he x :=
      Subtype.ext (smul_assoc c a.val x.val)
    rw [omegaMul_cls, omegaMul_cls, eq, map_smul, map_smul]

def Generates.equiv {w : Omega U D p} (h : Generates w) (i : ℤ) :
    U.space i ≃ₗ[K] Omega U D (i+p) :=
  LinearEquiv.ofBijective (generatorMap w i) (h i)

end Canonical

namespace AffineGroup
open Canonical
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A)

def cupDegree (j : ℤ) : Submodule K G.H := if 0 ≤ j then G.Hq j.toNat else ⊥

omit [Algebra.FiniteType K A] in
@[simp] theorem cupDegree_nat (n : ℕ) : G.cupDegree n = G.Hq n := by simp [cupDegree]

omit [Algebra.FiniteType K A] in
theorem cupDegree_neg {j : ℤ} (h : j < 0) : G.cupDegree j = ⊥ := by
  rw [cupDegree, ite_eq_right (not_le.mpr h)]

theorem cupDegree_mul {i j : ℤ} {x y : G.H} (hx : x ∈ G.cupDegree i) (hy : y ∈ G.cupDegree j) :
    x*y ∈ G.cupDegree (i+j) := by
  rcases lt_or_ge i 0 with h | h
  · rw [cupDegree_neg G h, Submodule.mem_bot] at hx
    rw [hx, zero_mul]
    exact Submodule.zero_mem _
  rcases lt_or_ge j 0 with h' | h'
  · rw [cupDegree_neg G h', Submodule.mem_bot] at hy
    rw [hy, mul_zero]
    exact Submodule.zero_mem _
  rw [cupDegree, ite_eq_left h] at hx
  rw [cupDegree, ite_eq_left h'] at hy
  rw [cupDegree, ite_eq_left (add_nonneg h h'), Int.toNat_add h h']
  exact G.Hq_mul hx hy

def cupGrading : IndexedAlgebra K G.H ℤ where
  space := G.cupDegree
  one := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, cupDegree_nat]
    exact Bar.one_mem_degree
  mul := G.cupDegree_mul

theorem cupAction_graded : Graded G.cupGrading G.cupAction := by
  intro g j x hx
  change x ∈ G.cupDegree j at hx
  change G.cupAction.act g x ∈ G.cupDegree j
  rw [G.cup_act]
  rcases lt_or_ge j 0 with h | h
  · rw [cupDegree_neg G h, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  rw [cupDegree, ite_eq_left h] at hx ⊢
  exact actH_graded g hx

def CanonicalShift (D : ℕ) : Prop :=
  ∃ w : Omega G.cupGrading D D, Generates w ∧
    ∀ g : G.Point K, G.cupAction_graded.omegaAction D D g w = w

end AffineGroup
end
end CharTwo
