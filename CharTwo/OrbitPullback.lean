import CharTwo.InvariantNormal
import CharTwo.Untwist

/-! # The orbit algebra of a geometric point -/
namespace CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} (X : G.AlgebraAction B) (y : B →ₐ[K] K)

/-- The reduced stabilizer on ground-field points. -/
def stabilizer : Subgroup (G.Point K) where
  carrier := {g | y.comp (X.act g) = y}
  one_mem' := by change y.comp (X.act 1) = y; rw [X.act_one]; rfl
  mul_mem' {g h} hg hh := by
    change y.comp (X.act (g*h)) = _
    rw [X.act_mul, ← AlgHom.comp_assoc, show y.comp (X.act g) = y from hg]
    exact hh
  inv_mem' {g} hg := by
    calc
      y.comp (X.act g⁻¹) = (y.comp (X.act g)).comp (X.act g⁻¹) := congrArg (fun p : B →ₐ[K] K => p.comp (X.act g⁻¹)) hg.symm
      _ = y := by rw [AlgHom.comp_assoc, ← X.act_mul, mul_inv_cancel, X.act_one]; rfl

theorem mem_stabilizer (g : G.Point K) :
    g ∈ X.stabilizer y ↔ y.comp (X.act g) = y := Iff.rfl

/-- Pullback by g ↦ g·y. The test-point action is a right action, so
the generic parameter is inverted here. -/
def orbitAt : B →ₐ[K] A :=
  X.point ((Algebra.ofId K A).comp y) G.generic⁻¹

theorem orbitAt_comp (g : G.Point R) :
    g.eval.comp (X.orbitAt y) = X.point ((Algebra.ofId K R).comp y) g⁻¹ := by
  rw [orbitAt, point_extend, map_inv, extend_generic]
  exact congrArg (X.point · g⁻¹) (AlgHom.ext fun b => g.eval.commutes _)

theorem point_at (g : G.Point K) :
    X.point ((Algebra.ofId K R).comp y) (base R g) =
      (Algebra.ofId K R).comp (y.comp (X.act g)) := by
  rw [act, point_extend, extend_base, point_extend, extend_base]
  rfl

theorem orbitAt_eval (g : G.Point K) (b : B) :
    g.eval (X.orbitAt y b) = y (X.act g⁻¹ b) := by
  have h := X.orbitAt_comp y g
  have e : base K g⁻¹ = g⁻¹ := by rfl
  rw [← e, point_at] at h
  exact DFunLike.congr_fun h b

theorem orbitAt_coefficient (b : B) :
    G.σ (X.orbitAt y b) = Representation.coeff X.rep y.toLinearMap b := by
  have he := X.orbitAt_comp y G.generic⁻¹
  rw [inv_inv] at he
  refine (DFunLike.congr_fun he b).trans ?_
  change productMap ((Algebra.ofId K A).comp y) G.generic.eval (X.ρ b) =
    slice y.toLinearMap (X.ρ b)
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, hs, ht, map_add]
  | tmul a c => rw [productMap_apply_tmul, slice_tmul, Algebra.smul_def]; rfl

theorem orbitAt_invariant (b : B) : X.orbitAt y b ∈ G.rightInvariants (X.stabilizer y) := by
  intro h hh
  have he := X.orbitAt_comp y (G.generic * base A h)
  rw [mul_inv_rev, ← base_inv, point_mul, point_at,
    (X.mem_stabilizer y h⁻¹).mp ((X.stabilizer y).inv_mem hh)] at he
  exact DFunLike.congr_fun he b

theorem orbitAt_act (g : G.Point K) (b : B) :
    X.orbitAt y (X.act g b) = G.regularL g (X.orbitAt y b) := by
  have he := X.orbitAt_comp y ((base A g)⁻¹ * G.generic)
  rw [mul_inv_rev, inv_inv, point_mul] at he
  refine Eq.trans ?_ (DFunLike.congr_fun he b).symm
  rw [act, ← AlgHom.comp_apply, X.point_extend, extend_base]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth)

include s in
theorem orbitAt_square {b : B} (hb : b ∈ X.firstInvariants) :
    X.orbitAt y b ∈ squares K A := by
  have he := (X.fixed_coeffs s b).mp hb y.toLinearMap
  rw [← X.orbitAt_coefficient y] at he
  have hh := map_mem_squares G.σ he
  rw [G.involutive] at hh
  exact hh

include s in
theorem orbitAt_root [IsAlgClosed K] {b : B} (hb : b ∈ X.firstInvariants) :
    ∃ a ∈ G.rightInvariants (X.stabilizer y), a^2 = X.orbitAt y b := by
  let := s.reduced
  let := G.coordinate_char
  obtain ⟨a, ha⟩ := (mem_squares_iff (K := K) _).mp (X.orbitAt_square y s hb)
  refine ⟨a, ?_, ha⟩
  intro g hg
  apply frobenius_inj A 2
  change G.rightPull g a ^ 2 = a ^ 2
  rw [← map_pow, ha]
  exact X.orbitAt_invariant y b g hg

end
end CharTwo.AffineGroup.AlgebraAction
