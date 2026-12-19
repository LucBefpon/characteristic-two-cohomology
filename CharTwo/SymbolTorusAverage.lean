import CharTwo.WeightSplitting

/-!
# Laurent coefficient extraction on a split action

Extend coefficient extraction linearly from Laurent polynomials to
functions on the torus. On each translated matrix coefficient, even
after a character shift, it computes the corresponding projection.
-/
namespace CharTwo
open CharTwo.Lattice Symbol
noncomputable section
set_option autoImplicit false

variable {K V : Type} [Field K] [Infinite K] {r : ℕ} [AddCommGroup V] [Module K V]

namespace Lattice

def charFn (K : Type) [Field K] (i : Lattice r) : TorusPoints K r → K :=
  fun t => character i t

theorem independent_charFn : LinearIndependent K (charFn K (r := r)) := by
  apply linearIndependent_iff'.mpr
  intro S c h
  apply coefficient_zero (K := K) S c
  intro t
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,charFn,smul_eq_mul,mul_comm]
    using congrFun h t

def extract (K : Type) [Field K] [Infinite K] (i : Lattice r) :
    (TorusPoints K r → K) →ₗ[K] K :=
  (Finsupp.lapply i).comp (LinearMap.exists_leftInverse_of_injective
    (Finsupp.linearCombination K (charFn K (r := r)))
    (LinearMap.ker_eq_bot.mpr independent_charFn)).choose

theorem extract_character (i j : Lattice r) :
    extract K i (fun t => (character j t : K)) = if i = j then 1 else 0 := by
  let w := Finsupp.linearCombination K (charFn K (r := r))
  have h := LinearMap.exists_leftInverse_of_injective w
    (LinearMap.ker_eq_bot.mpr independent_charFn)
  have he : (fun t => (character j t : K)) = w (Finsupp.single j 1) := by
    simp only [w,Finsupp.linearCombination_single,one_smul]
    rfl
  rw [he]
  change (h.choose (w (Finsupp.single j 1))) i = _
  rw [← LinearMap.comp_apply,h.choose_spec,LinearMap.id_apply,Finsupp.single_apply]
  by_cases h : i = j <;> simp [h,eq_comm]

theorem extract_mul (i : Lattice r) (c : K) (f : TorusPoints K r → K) :
    extract K i (fun t => c * f t) = c * extract K i f := map_smul _ c f

theorem extract_self (i : Lattice r) (c : K) :
    extract K i (fun t => (character i t : K) * c) = c := by
  simp only [mul_comm _ c,extract_mul,extract_character,ite_true,mul_one]

end Lattice

namespace AffineGroup.Flag.Data
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
  {π : Action K (G.Point K) V} (s : d.weights.Split π)

theorem extract_shift (i j : F.P) (f : V →ₗ[K] K) (x : V) :
    Lattice.extract K (j+i) (fun t => (character j t : K) * f (π (F.T.τ t) x)) =
      f (s.proj i x) := by
  have he (k : F.P) (t : TorusPoints K F.rank) :
      π (F.T.τ t) (s.proj k x) = (character k t : K) • s.proj k x :=
    (s.weight_proj k x _ ⟨t,rfl⟩).trans (congrArg (· • s.proj k x) (F.T.χ_apply k t))
  have hf : (fun t => (character j t : K) * f (π (F.T.τ t) x)) =
      ∑ k ∈ s.support x, fun t => f (s.proj k x) * (character (j+k) t : K) := by
    funext t
    conv_lhs => rw [← s.sum_proj x,map_sum,map_sum,Finset.mul_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he,map_smul,smul_eq_mul,character_add,Units.val_mul]
    ring
  rw [hf,map_sum,Finset.sum_eq_single i]
  · rw [extract_mul,extract_character,ite_eq_left rfl,mul_one]
  · intro k _ hk
    rw [extract_mul,extract_character,ite_eq_right (fun h => hk (add_left_cancel h.symm)),mul_zero]
  · intro hi
    rw [show s.proj i x = 0 from s.zero_outside hi,map_zero,extract_mul,zero_mul]

theorem extract_value (i : F.P) (f : V →ₗ[K] K) (x : V) :
    Lattice.extract K i (fun t => f (π (F.T.τ t) x)) = f (s.proj i x) := by
  simpa only [zero_add,character_zero,Units.val_one,one_mul] using d.extract_shift s i 0 f x

end AffineGroup.Flag.Data
end
end CharTwo
