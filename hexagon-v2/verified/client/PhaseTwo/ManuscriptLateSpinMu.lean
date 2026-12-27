import PhaseTwo.ManuscriptLateSpinLattice

/-! # Corollary 12.4, order two in the torus detected by the spin character -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
namespace Diagram
variable (c : Diagram d n alt)

open PhaseTwo.DerivedCover
variable {R : Type} [CommRing R]

def axisPoint : Rˣ →* (Fin F.rank → Rˣ) where
  toFun z i := z ^ c.axis i
  map_one' := by ext; simp
  map_mul' x y := by funext i; exact mul_zpow _ _ _

theorem evaluate (z : Rˣ) (a : F.P) :
    (monomials (c.axisPoint z) a).toMul = z ^ Lattice.pair a c.axis := by
  rw [monomial_test,Lattice.pair]
  generalize (Finset.univ : Finset (Fin F.rank)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]
    congr 1
    change (z ^ c.axis i) ^ a i = _
    rw [← zpow_mul,mul_comm]

theorem spin_eval (z : Rˣ) :
    (monomials (c.axisPoint z) c.character).toMul = z := by
  rw [c.evaluate,c.axis_character,zpow_one]

theorem axis_killed (z : Rˣ) (hz : z^2 = 1) (i : Fin n) :
    monomials (c.axisPoint z) (c.u i) = 0 := by
  apply Additive.toMul.injective
  rw [c.evaluate]
  obtain ⟨m,hm⟩ := c.axis_weight i
  rw [hm,← two_mul,zpow_mul,show z ^ (2 : ℤ) = z^2 by rfl,hz,one_zpow]
  rfl

theorem classify (t : Fin F.rank → Rˣ) (h : ∀ i, monomials t (c.u i) = 0) :
    ∃ z : Rˣ, z^2 = 1 ∧ c.axisPoint z = t := by
  let z := (monomials t c.character).toMul
  have hz : z^2 = 1 := by
    have he := congrArg (monomials t) c.twice_character
    simp only [map_add,map_sum,h,Finset.sum_const_zero] at he
    rw [pow_two]
    exact congrArg Additive.toMul he
  refine ⟨z,hz,?_⟩
  have he := c.generate (monomials (c.axisPoint z)) (monomials t)
    (fun i => (c.axis_killed z hz i).trans (h i).symm)
    (Additive.toMul.injective (c.spin_eval z))
  funext j
  have hh := DFunLike.congr_fun he (Pi.single j 1)
  rw [monomials_single,monomials_single] at hh
  exact congrArg Additive.toMul hh

end Diagram
end
end PhaseTwo.ManuscriptLate.Orthogonal
