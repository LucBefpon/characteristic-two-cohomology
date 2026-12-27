import PhaseTwo.CentralCocycleRows

/-!
# Descent through the full Peter–Weyl filtration

The defect is scalar, so it disappears in every positive-height row.
Iterating the row correction leaves only a regular scalar cochain.
-/

noncomputable section
namespace PhaseTwo.CentralCocycle
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

variable {b : G.Point K → A} {c : G.Point K → G.Point K → K}

theorem reduce (red : G.Reductive) (q : d.SectionData) (hs : ∀ n, Function.Surjective (rows q n))
    (n : ℕ) (hb : ∀ g, b g ∈ stage q (n+1)) (hr : RegularFamily G b) (hd : Defect G b c) :
    ∃ B : G.Point K → A, RegularFamily G B ∧ Defect G B c ∧ ∀ g, B g ∈ stage q 1 := by
  induction n generalizing b with
  | zero => exact ⟨b,hr,hd,hb⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := lower red q hs (n+1) (Nat.succ_pos n) hb hr hd
    exact ih hv (hr.sub (regular_difference G v)) (hd.shift v)

omit [CharP K 2] in
theorem scalar_split [IsDomain A] (q : d.SectionData) (hb : ∀ g, b g ∈ stage q 1)
    (hr : RegularFamily G b) (hd : Defect G b c) :
    ∃ a : A, ∀ x y : G.Point K, c x y = x.eval a + y.eval a - (x*y).eval a := by
  obtain ⟨a,ha⟩ := hr G.ε.toLinearMap
  have he (g : G.Point K) : b g = algebraMap K A (g.eval a) := by
    rw [ha]
    exact stage_one q (hb g)
  refine ⟨G.σ a, fun x y => ?_⟩
  rw [← Point.inv_eval,← Point.inv_eval,← Point.inv_eval,mul_inv_rev]
  have h := hd y⁻¹ x⁻¹
  rw [inv_inv,inv_inv,he,he,he,regularL_apply,AlgHom.commutes] at h
  have h' := congrArg G.ε h
  rw [map_add,map_add,AlgHom.commutes,AlgHom.commutes,AlgHom.commutes,AlgHom.commutes,
    Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,
    Algebra.algebraMap_self_apply] at h'
  linear_combination h'

end PhaseTwo.CentralCocycle
