import CharTwo.SymbolRankOneGauss

/-!
# Coefficients on equivariant paths in a representation

For a path of torus weight a acting on a vector of weight i, the
coefficient of order n is exactly the projection to weight i+n a
at the point of the path with parameter one.
-/
namespace CharTwo
open CharTwo.Lattice Symbol Polynomial
noncomputable section
set_option autoImplicit false

variable {K : Type} [Field K] [Infinite K] {r : ℕ}

namespace Lattice

def ray (i a : Lattice r) (n : ℕ) := i + (n : ℤ) • a

theorem ray_injective (i : Lattice r) {a : Lattice r} (ha : a ≠ 0) :
    Function.Injective (ray i a) := fun _ _ he =>
  Int.ofNat_injective (smul_left_injective ℤ ha (add_left_cancel he))

theorem ray_zero (i a : Lattice r) : ray i a 0 = i := by simp [ray]

omit [Infinite K] in
theorem character_ray (i a : Lattice r) (n : ℕ) (t : TorusPoints K r) :
    (character (ray i a n) t : K) = (character i t : K) * (character a t : K)^n := by
  rw [ray,character_add,character_smul,zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val]

theorem extract_polynomial (i : Lattice r) {a : Lattice r} (ha : a ≠ 0) (n : ℕ) (p : K[X]) :
    Lattice.extract K (ray i a n) (fun t => (character i t : K) * p.eval (character a t : K)) =
    p.coeff n := by
  have he : (fun t => (character i t : K) * p.eval (character a t : K)) =
      ∑ j ∈ Finset.range (p.natDegree+1),
        fun t : TorusPoints K r => p.coeff j * (character (ray i a j) t : K) := by
    funext t
    rw [eval_eq_sum_range,Finset.mul_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [character_ray,mul_left_comm]
  rw [he,map_sum,Finset.sum_eq_single n]
  · rw [extract_mul,extract_character,ite_eq_left rfl,mul_one]
  · intro j _ hj
    rw [extract_mul,extract_character,ite_eq_right (fun h => hj (ray_injective i ha h.symm)),mul_zero]
  · intro hn
    rw [Finset.mem_range] at hn
    rw [extract_mul,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n),zero_mul]

end Lattice

namespace AffineGroup.Flag.Path.Scaled
open Point
variable {A V : Type} [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {π : Action K (G.Point K) V} {i a : F.P} {x : V} {P : G.Point K[X]}
    (s : d.weights.Split π) (reg : RegularCoefficients π)
    (h : Scaled F a P) (ha : a ≠ 0) (hx : x ∈ d.weights.eig π i)

def component (s : d.weights.Split π) (i a : F.P) (P : G.Point K[X]) (x : V) (n : ℕ) : V :=
  s.proj (ray i a n) (π (specializeAt 1 P) x)

include ha in
theorem finite : Set.Finite {n | component s i a P x n ≠ 0} := by
  apply ((s.support (π (specializeAt 1 P) x)).finite_toSet.preimage
    (ray_injective i ha).injOn).subset
  intro n hn
  by_contra hm
  exact hn (s.zero_outside hm)

include reg h ha hx

theorem coordinates (e : V →ₗ[K] K) :
    ∃ p : K[X], (∀ z : K, p.eval z = e (π (specializeAt z P) x)) ∧
      ∀ n : ℕ, e (component s i a P x n) = p.coeff n := by
  obtain ⟨b,hb⟩ := reg e x
  let p := P.eval b
  have he (z : K) : p.eval z = e (π (specializeAt z P) x) :=
    (specializeAt_eval P z b).symm.trans (hb _)
  refine ⟨p,he,fun n => ?_⟩
  rw [component,← d.extract_value,← extract_polynomial i ha n p]
  apply congrArg
  funext t
  have hu := h.scaling t 1
  rw [mul_one] at hu
  have ht : F.T.τ t * specializeAt 1 P =
      specializeAt (character a t : K) P * F.T.τ t := by rw [← hu,inv_mul_cancel_right]
  have hw : π (F.T.τ t) x = (character i t : K) • x :=
    (hx _ ⟨t,rfl⟩).trans (congrArg (· • x) (F.T.χ_apply _ _))
  rw [← mul_apply_eq_comp,← map_mul,ht,map_mul,mul_apply_eq_comp,hw,map_smul,map_smul,
    smul_eq_mul,he]

theorem initial : component s i a P x 0 = x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro e
  obtain ⟨p,hp,hq⟩ := coordinates s reg h ha hx e
  rw [map_sub,hq,coeff_zero_eq_eval_zero,hp,h.center,map_one,one_apply_eq_self,sub_self]

end AffineGroup.Flag.Path.Scaled
end
end CharTwo
