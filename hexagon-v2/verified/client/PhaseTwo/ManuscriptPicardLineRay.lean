import PhaseTwo.ManuscriptPicardLinePower
import CharTwo.SymbolBorelConjugate

/-!
# Pullback from the affine cone of a projective flag orbit

A regular function invariant under the stabilizer of the line is constant
on nonzero rays. Multiply by one linear coordinate before rational descent
to account also for the collapsed fibre at zero.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace FlagImage

open CharTwo CharTwo.AffineGroup CharTwo.Projective CharTwo.Symbol
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {ρ : CharTwo.Symbol.Action K (G.Point K) V} {v : V} {D : Set V}
    {a : A} {p : ℕ}

def Fixed (S : Subgroup (G.Point K)) (a : A) : Prop :=
  ∀ g : G.Point K, ∀ s ∈ S, (g*s).eval a = g.eval a

def orbitFamily (ρ : CharTwo.Symbol.Action K (G.Point K) V) (v : V) (e : A →ₐ[K] K) :=
  ρ ⟨e⟩ v

theorem regular (h : Flag.RegularCoefficients ρ) (v : V) : Family (orbitFamily ρ v) := by
  intro e
  obtain ⟨b,hb⟩ := h e v
  exact ⟨b,fun x => hb ⟨x⟩⟩

variable [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]
    (h : Flag.RegularCoefficients ρ) (v : V)

scoped instance polynomialFinite (K : Type) [Field K] [Algebra K A] [Algebra.FiniteType K A] :
    Algebra.FiniteType K A[X] :=
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A) (inferInstance : Algebra.FiniteType A A[X])

def ray : pol K V →ₐ[K] A[X] := (regular h v).line_family.pull

def vector (ρ : CharTwo.Symbol.Action K (G.Point K) V) (v : V) (x : A[X] →ₐ[K] K) : V :=
  x X • ρ ⟨x.comp CAlgHom⟩ v

theorem ray_apply (d : pol K V) (x : A[X] →ₐ[K] K) : x (ray h v d) = d.val (vector ρ v x) :=
  (regular h v).line_family.apply x d

theorem linear_ray (e : V →ₗ[K] K) :
    ray h v (coord e) = C ((regular h v).pull (coord e)) * X := by
  apply test_eq K
  intro x
  rw [ray_apply,map_mul]
  change e (x X • ρ ⟨x.comp CAlgHom⟩ v) = x.comp CAlgHom ((regular h v).pull (coord e)) * x X
  rw [Family.apply,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem ray_nonzero {e : V →ₗ[K] K} (he : e v ≠ 0) :
    ray h v (coord e) ≠ 0 := by
  rw [linear_ray]
  apply mul_ne_zero _ X_ne_zero
  apply C_ne_zero.mpr
  intro hz
  have hv := (regular h v).apply (1 : G.Point K).eval (coord e)
  rw [hz,map_zero] at hv
  change (0:K) = e (ρ 1 v) at hv
  rw [map_one,one_apply_eq_self] at hv
  exact he hv.symm

theorem same_ray (x y : A[X] →ₐ[K] K)
    (he : x.comp (ray h v).range.val = y.comp (ray h v).range.val) :
    vector ρ v x = vector ρ v y := by
  by_contra hn
  obtain ⟨e,hu⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.mpr hn)
  apply hu
  rw [map_sub,sub_eq_zero]
  have hh : x (ray h v (coord e)) = y (ray h v (coord e)) :=
    DFunLike.congr_fun he ((ray h v).rangeRestrict (coord e))
  rw [ray_apply,ray_apply] at hh
  exact hh

omit [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A] in
theorem value_eq (ha : Fixed (Projective.line ρ v) a) {x y : A[X] →ₐ[K] K}
    (he : vector ρ v x = vector ρ v y) (hn : vector ρ v y ≠ 0) : x (C a) = y (C a) := by
  let g : G.Point K := ⟨x.comp CAlgHom⟩
  let k : G.Point K := ⟨y.comp CAlgHom⟩
  have hy : y X ≠ 0 := fun h => hn (by rw [vector,h,zero_smul])
  change x X • ρ g v = y X • ρ k v at he
  have hl : g⁻¹*k ∈ Projective.line ρ v := by
    refine ⟨(y X)⁻¹ * x X,?_⟩
    apply smul_right_injective V hy
    dsimp only
    rw [map_mul,mul_apply_eq_comp,←map_smul,←he,map_smul,←mul_apply_eq_comp,←map_mul,
      inv_mul_cancel,map_one,one_apply_eq_self,smul_smul,mul_inv_cancel_left₀ hy]
  have hh := ha g _ hl
  rw [mul_inv_cancel_left] at hh
  exact hh.symm

theorem constant_ray (ha : Fixed (Projective.line ρ v) a) (e : V →ₗ[K] K) :
    Fiber.Constant (ray h v).range.val (C a * ray h v (coord e)) := by
  intro x y hh
  have he := same_ray h v x y hh
  rw [map_mul,map_mul,ray_apply,ray_apply,he]
  by_cases hn : vector ρ v y = 0
  · change _ * e _ = _ * e _
    rw [hn,map_zero,mul_zero,mul_zero]
  rw [value_eq v ha he hn]

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
