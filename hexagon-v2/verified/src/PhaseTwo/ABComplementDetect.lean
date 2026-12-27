import PhaseTwo.ABComplementOdd
import PhaseTwo.RepSubtorus

/-! # A finite set of conjugation weights detects all torus centralizers -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}


variable [Infinite K]

def Active (T : G.Torus r) (x : G.Point K) (i : Lattice r) : Prop :=
  ∃ a ∈ T.testWeights.eig G.diagonal i, x.eval a ≠ 0

theorem diagonal_value {i : Lattice r} {a : A} (h : a ∈ T.testWeights.eig G.diagonal i)
    (t : TorusPoints K r) (x : G.Point K) :
    ((conjugate (T.τ t)).point x).eval a = (character i t : K)*x.eval a := by
  rw [Hom.point_eval, ← G.diagonal_apply, T.test_eig_iff.mp h t, map_smul, smul_eq_mul]

omit [Infinite K] in
theorem conjugate_eq_iff (x y : G.Point K) :
    (conjugate y).point x = x ↔ y*x = x*y := by
  rw [conjugate_at,mul_assoc,inv_mul_eq_iff_eq_mul,eq_comm]

theorem Active.trivial {i : Lattice r} (hi : Active T x i)
    {t : TorusPoints K r} (h : T.τ t * x = x * T.τ t) : character i t = 1 := by
  obtain ⟨a,ha,hx⟩ := hi
  have he := diagonal_value ha t x
  rw [(conjugate_eq_iff _ _).mpr h] at he
  exact Units.ext (mul_right_cancel₀ hx (he.symm.trans (one_mul _).symm))

theorem finite_detection [Algebra.FiniteType K A] (T : G.Torus r) :
    ∃ E : Finset (Lattice r), ∀ (x : G.Point K) (t : TorusPoints K r),
      T.τ t * x = x * T.τ t ↔ ∀ i ∈ E, Active T x i → character i t = 1 := by
  classical
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  choose F b hb _ eq using T.diagonal_split
  refine ⟨S.biUnion F,fun x t => ⟨fun h _ _ hi => hi.trivial h,fun h => ?_⟩⟩
  apply (conjugate_eq_iff _ _).mp
  apply Point.ext
  apply AlgHom.ext_of_adjoin_eq_top hS
  intro a ha
  rw [← eq a,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [diagonal_value (hb a i)]
  by_cases hz : x.eval (b a i) = 0
  · rw [hz,mul_zero]
  rw [h i (Finset.mem_biUnion.mpr ⟨a,ha,hi⟩) ⟨_,hb a i,hz⟩,Units.val_one,one_mul]

end
end PhaseTwo.ABComplement
