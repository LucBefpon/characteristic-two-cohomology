import PhaseTwo.ResidualProductGenerate

/-!
# The pullback contains every square and both units of each B coordinate
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

open _root_.PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge
open MvPolynomial
variable {C D ι : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {p q : ℕ}

namespace OpenProduct

def squarePreimage [CharP K 2] (L : Subalgebra K R) : Subalgebra K R where
  carrier := {x | x^2 ∈ L}
  zero_mem' := by change (0 : R)^2 ∈ L; rw [zero_pow (by decide : 2 ≠ 0)]; exact L.zero_mem
  one_mem' := by change (1 : R)^2 ∈ L; rw [one_pow]; exact L.one_mem
  add_mem' := by
    intro x y hx hy
    change (x+y)^2 ∈ L
    rw [AffineGroup.add_sq K]
    exact L.add_mem hx hy
  mul_mem' := by
    intro x y hx hy
    change (x*y)^2 ∈ L
    rw [mul_pow]
    exact L.mul_mem hx hy
  algebraMap_mem' k := L.pow_mem (L.algebraMap_mem k) 2

theorem units_mem {v : Rˣ} {y : Bˣ} {x : N.Point R}
    (h : Units.map x.eval.toRingHom.toMonoidHom y = v)
    {L : Subalgebra K R} (he : ∀ g, x.eval g ∈ L) : v.val ∈ L ∧ v⁻¹.val ∈ L := by
  subst v
  rw [← map_inv]
  exact ⟨he y.val,he y⁻¹.val⟩

theorem units_square_mem [CharP K 2] {v : Rˣ} {y : Bˣ} {x : N.Point R}
    (h : Units.map x.eval.toRingHom.toMonoidHom y = v^2)
    {L : Subalgebra K R} (he : ∀ g, x.eval g ∈ L) :
    v.val ∈ squarePreimage L ∧ v⁻¹.val ∈ squarePreimage L := by
  have hi := units_mem (N := N) (x := x) h he
  change (v.val)^2 ∈ L ∧ (v⁻¹.val)^2 ∈ L
  rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,inv_pow]
  exact hi

end OpenProduct

namespace FactorUnits
open OpenProduct

variable [Infinite K] {c : CocharacterForm F w π ρ}
    (u : FactorUnits c (fixed θ) S) (sep : N.separating)
    (z : TorusPosition F w π U S θ) (e : Hull.Coord (fixed θ) →ₐ[K] C) (ι : Type)
include u sep z

theorem substitution_ta (i : Fin (a_w w)) :
    ((ta K ι (a_w w) (s-a_w w) C i)^2).val ∈ (c.substitution U θ e ι).range ∧
    ((ta K ι (a_w w) (s-a_w w) C i)^2)⁻¹.val ∈ (c.substitution U θ e ι).range := by
  exact units_mem (x := c.chartValue U θ e ι) (y := u.first i)
    (congrFun (u.recover sep z (ta K ι _ _ C) (tb K ι _ _ C) ⟨(base K ι _ _ C).comp e⟩).1 i)
    (fun g => ⟨MvPolynomial.C g,c.substitution_C U θ e ι g⟩)

theorem substitution_tb (i : Fin (s-a_w w)) :
    (tb K ι (a_w w) (s-a_w w) C i).val ∈ (c.substitution U θ e ι).range ∧
    (tb K ι (a_w w) (s-a_w w) C i)⁻¹.val ∈ (c.substitution U θ e ι).range := by
  exact units_mem (x := c.chartValue U θ e ι) (y := u.second i)
    (congrFun (u.recover sep z (ta K ι _ _ C) (tb K ι _ _ C) ⟨(base K ι _ _ C).comp e⟩).2 i)
    (fun g => ⟨MvPolynomial.C g,c.substitution_C U θ e ι g⟩)

variable {e}

theorem substitution_squares [CharP K 2] (he : Function.Surjective e) :
    Local.Squares (c.substitution U θ e ι).toRingHom := by
  let L := (c.substitution U θ e ι).range
  have hs : ∀ x, x ∈ squarePreimage L := by
    refine generated _ ?_ ?_ ?_ ?_
    · intro y
      obtain ⟨g,rfl⟩ := he y
      obtain ⟨b,hb⟩ := u.fixed_squares sep z g
      exact ⟨MvPolynomial.C b,(c.substitution_C U θ e ι b).trans
        (hb (ta K ι _ _ C) (tb K ι _ _ C) ⟨(base K ι _ _ C).comp e⟩)⟩
    · intro i
      exact L.pow_mem ⟨X i,c.substitution_X U θ e ι i⟩ 2
    · intro i
      exact units_square_mem (x := c.chartValue U θ e ι) (y := u.first i)
        (congrFun (u.recover sep z (ta K ι _ _ C) (tb K ι _ _ C) ⟨(base K ι _ _ C).comp e⟩).1 i)
        (fun g => ⟨MvPolynomial.C g,c.substitution_C U θ e ι g⟩)
    intro i
    have h := u.substitution_tb sep z e ι i
    exact ⟨L.pow_mem h.1 2,L.pow_mem h.2 2⟩
  exact hs

end FactorUnits

end
end PhaseTwo.Residual

