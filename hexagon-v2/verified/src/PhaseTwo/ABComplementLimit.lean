import PhaseTwo.ABComplementConjugacy
import CharTwo.LocalTorusSolvable

/-! # Cocharacter limits and the contracting radical -/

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


def Limit (T : G.Torus r) (η : Lattice r) (x y : G.Point K) : Prop :=
  ∀ a : A, ∃ p : K[X], p.eval 0 = y.eval a ∧
    ∀ z : Kˣ, p.eval (z : K) = (T.flow η z x).eval a

theorem Limit.mul (h : Limit T η x y) (k : Limit T η u v) :
    Limit T η (x*u) (y*v) := by
  intro a
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset (G.Δ a)
  choose p hp ep using h
  choose q hq eq using k
  refine ⟨∑ i ∈ S, p i.1 * q i.2,?_,fun z => ?_⟩
  · rw [Point.mul_eval,hS]
    simp only [eval_finsetSum,eval_mul,hp,hq,map_sum,productMap_apply_tmul]
  · rw [map_mul,Point.mul_eval,hS]
    simp only [eval_finsetSum,eval_mul,ep,eq,map_sum,productMap_apply_tmul]

theorem Limit.inv (h : Limit T η x y) : Limit T η x⁻¹ y⁻¹ := by
  intro a
  obtain ⟨p,hp,ep⟩ := h (G.σ a)
  refine ⟨p,?_,fun z => by rw [ep,map_inv,Point.inv_eval]⟩
  rwa [Point.inv_eval]

theorem Limit.one (T : G.Torus r) (η : Lattice r) : Limit T η 1 1 :=
  fun a => ⟨C ((1 : G.Point K).eval a),eval_C,fun z => by rw [map_one,eval_C]⟩

theorem Limit.pow (h : Limit T η x y) (n : ℕ) : Limit T η (x^n) (y^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Limit.one T η
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem limit_one_iff : Limit T η x 1 ↔ x ∈ T.rising η := by
  change _ ↔ T.Collapses η x
  simp only [Limit, Torus.Collapses, Point.one_eval, Algebra.algebraMap_self_apply]

def parabolic (T : G.Torus r) (η : Lattice r) : Subgroup (G.Point K) where
  carrier := {x | ∃ y, Limit T η x y}
  one_mem' := ⟨1,Limit.one T η⟩
  mul_mem' := by
    rintro _ _ ⟨y,hy⟩ ⟨v,hv⟩
    exact ⟨_,hy.mul hv⟩
  inv_mem' := by
    rintro _ ⟨y,hy⟩
    exact ⟨_,hy.inv⟩

theorem rising_le : T.rising η ≤ parabolic T η := fun _ h => ⟨1,limit_one_iff.mpr h⟩

theorem Limit.unique [Infinite K] (h : Limit T η x y) (k : Limit T η x v) : y = v := by
  apply Point.ext
  ext a
  obtain ⟨p,hp,ep⟩ := h a
  obtain ⟨q,hq,eq⟩ := k a
  have hpq : p = q := poly_units_ext fun z => (ep z).trans (eq z).symm
  rw [← hp, ← hq, hpq]

end
end PhaseTwo.ABComplement
