import Extension.TangentAndRees
import CharTwo.FamilyFinite
import CharTwo.Untwist

/-!
# Removing embedded nilpotents over the normal locus in characteristic two

Use Noetherianity over the squares to bound denominators in a Rees ring.
-/
namespace CharTwo.AstraSprint
noncomputable section
open CharTwo.Extension.TangentAndRees
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K R C B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing R] [CommRing C] [CommRing B]

section Bound
variable (K) [Algebra K C] [Algebra.FiniteType K C] [IsDomain C]

include K in
theorem square_bound (t : C) :
    ∃ N : ℕ, ∀ x : C, (t ^ (N + 1)) ^ 2 ∣ x ^ 2 → t ∣ x := by
  let S := squares K C
  let _ : IsNoetherianRing S :=
    Local.noetherian_of_squares (K := K) S.val.toRingHom Subtype.val_injective
      (fun c => ⟨⟨_, S.algebraMap_mem c⟩, rfl⟩)
      (fun x => ⟨⟨_, sq_mem K x⟩, rfl⟩)
  let _ : Module.Finite S C := subalgebra_finite_of_sq_mem S (sq_mem K)
  let _ : IsNoetherian S C := isNoetherian_of_isNoetherianRing_of_finite S C
  let D : ℕ → Submodule S C := fun n =>
    { carrier := {a | (t ^ n) ^ 2 * a ∈ S}
      zero_mem' := by simpa only [mul_zero, Set.mem_ofPred_eq] using S.zero_mem
      add_mem' := fun {a b} ha hb => by
        change (t ^ n) ^ 2 * (a + b) ∈ S
        rw [mul_add]
        exact S.add_mem ha hb
      smul_mem' := fun c a ha => by
        change (t ^ n) ^ 2 * (c.val * a) ∈ S
        rw [mul_left_comm]
        exact S.mul_mem c.property ha }
  have mono : Monotone D := by
    apply monotone_nat_of_le_succ
    intro n a ha
    change (t ^ (n+1)) ^ 2 * a ∈ S
    rw [pow_succ' t n, mul_pow, mul_assoc]
    exact S.mul_mem (sq_mem K _) ha
  obtain ⟨N, hn⟩ := WellFoundedGT.monotone_chain_condition
    (⟨D, mono⟩ : ℕ →o Submodule S C)
  refine ⟨N, ?_⟩
  rintro x ⟨a, ha⟩
  have he : D N = D (N+1) := hn _ (Nat.le_succ N)
  have hmem : a ∈ D N := by
    rw [he]
    change (t ^ (N+1)) ^ 2 * a ∈ S
    rw [← ha]
    exact sq_mem K x
  obtain ⟨y, hy⟩ := (mem_squares_iff (K := K) ((t ^ N)^2 * a)).mp hmem
  have hxy : x ^ 2 = (t * y) ^ 2 := by
    rw [ha, pow_succ' t N, mul_pow, mul_pow, hy, mul_assoc]
  have hzero : (x + t*y)^2 = 0 := by
    rw [AffineGroup.add_sq K, hxy, twice K]
  have hchar : t*y + t*y = 0 := twice K _
  exact ⟨y, add_right_cancel ((IsReduced.eq_zero _ ⟨2, hzero⟩).trans hchar.symm)⟩
end Bound

section Local
variable [IsDomain B]

/-- At a normal prime, a fraction whose square belongs to B already belongs
to the local ring. Return a numerator and denominator in B itself. -/
theorem clear_square_root (M : Submonoid B) (hle : M ≤ nonZeroDivisors B)
    (hn : IsIntegrallyClosed (Localization M))
    {s y a : B} (hs : s ≠ 0) (he : y^2 = s^2 * a) :
    ∃ w b : B, w ∈ M ∧ w * y = s * b := by
  let L := Localization M
  let _ : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L hle
  let j := algebraMap B L
  have hj : Function.Injective j := IsLocalization.injective L hle
  let i := algebraMap L (FractionRing L)
  have hi : Function.Injective i := IsFractionRing.injective _ _
  have hs' : i (j s) ≠ 0 := (map_ne_zero_iff _ hi).mpr ((map_ne_zero_iff _ hj).mpr hs)
  have hint : IsIntegral L (i (j y) / i (j s)) := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    have hq : (i (j y) / i (j s)) ^ 2 = i (j a) := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hs'), ← map_pow, ← map_pow, he,
        map_mul, map_mul, map_pow, map_pow, mul_comm]
    rw [hq]
    exact isIntegral_algebraMap
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hy : c * j s = j y := hi ((map_mul i _ _).trans ((eq_div_iff hs').mp hc))
  obtain ⟨⟨b, w⟩, hw⟩ := IsLocalization.surj M c
  change c * j w.val = j b at hw
  refine ⟨w.val, b, w.property, hj ?_⟩
  rw [map_mul, map_mul, ← hw, ← hy]
  ring
end Local

section Saturation
variable [IsDomain R] [IsDomain C] [IsDomain B]
  (j : R →+* C) (hj : Function.Injective j)
  (sq : ∀ x : C, ∃ a, j a = x^2) (t : R) (ht : Prime t)
  (f : C →+* B) (htf : f (j t) = 0)

omit [IsDomain C] in
include hj sq ht htf in
/-- Clear denominators in the square subring using the prime parameter t. -/
theorem symbolic_square {s x y : C} {k : ℕ}
    (hs : f s ≠ 0) (he : s*x = (j t)^k * y) :
    ∃ a : C, x^2 = ((j t)^k)^2 * a ∧ y^2 = s^2 * a := by
  obtain ⟨u, hu⟩ := sq s
  obtain ⟨v, hv⟩ := sq x
  obtain ⟨w, hw⟩ := sq y
  have htu : ¬ t ∣ u := by
    rintro ⟨z, hz⟩
    apply pow_ne_zero 2 hs
    rw [← map_pow, ← hu, hz, map_mul, map_mul, htf, zero_mul]
  have hrel : u * v = t ^ (k*2) * w := by
    apply hj
    rw [map_mul, map_mul, hu, hv, hw, map_pow, pow_mul, ← mul_pow, he, mul_pow]
  obtain ⟨a, ha⟩ := ht.pow_dvd_of_dvd_mul_left (k*2) htu (b := v) ⟨w,hrel⟩
  refine ⟨j a, by rw [← hv, ha, map_mul, map_pow, pow_mul], ?_⟩
  have hw' : w = u*a := by
    apply mul_left_cancel₀ (pow_ne_zero (k*2) ht.ne_zero)
    rw [← hrel, ha, mul_left_comm]
  rw [← hw, hw', map_mul, hu]

variable [Algebra K C] [Algebra.FiniteType K C]

include K hj sq ht htf in
/-- If elements killing the reduction are divisible by t at the generic point,
they are divisible at every normal point of the reduction. The multiplier
returned is a unit there. -/
theorem cancel_at_normal (hf : Function.Surjective f)
    (hgen : ∀ x, f x = 0 → ∃ s, f s ≠ 0 ∧ j t ∣ s*x)
    (M : Submonoid B) (hle : M ≤ nonZeroDivisors B) (hn : IsIntegrallyClosed (Localization M))
    (x : C) (hx : f x = 0) :
    ∃ u : C, f u ∈ M ∧ j t ∣ u*x := by
  obtain ⟨N, hN⟩ := square_bound K (j t)
  have improve : ∀ n : ℕ, ∃ u z s y : C, f u ∈ M ∧ f s ≠ 0 ∧
      s * (u*x - j t*z) = j t ^ (n+1) * y := by
    intro n
    induction n with
    | zero =>
      obtain ⟨s, hs, y, hy⟩ := hgen _ hx
      exact ⟨1, 0, s, y, by rw [map_one]; exact M.one_mem, hs, by simpa using hy⟩
    | succ n ih =>
      obtain ⟨u,z,s,y,hu,hs,he⟩ := ih
      obtain ⟨a, _, ha⟩ := symbolic_square j hj sq t ht f htf hs he
      have hrel : (f y)^2 = (f s)^2 * f a := by rw [← map_pow, ha, map_mul, map_pow]
      obtain ⟨w', b', hw, hb⟩ := clear_square_root M hle hn hs hrel
      obtain ⟨w, rfl⟩ := hf w'
      obtain ⟨b, rfl⟩ := hf b'
      obtain ⟨c, hc, d, hd⟩ := hgen (w*y - s*b) (by rw [map_sub, map_mul, map_mul, hb, sub_self])
      refine ⟨w*u, w*z + (j t)^n*b, c*s, d, ?_, ?_, ?_⟩
      · rw [map_mul]
        exact M.mul_mem hw hu
      · rw [map_mul]
        exact mul_ne_zero hc hs
      · calc
          _ = c * (w * (s * (u*x - j t*z)) - (j t)^(n+1) * (s*b)) := by ring
          _ = (j t)^(n+1) * (c * (w*y - s*b)) := by rw [he]; ring
          _ = _ := by rw [hd, pow_succ _ (n+1), mul_assoc]
  obtain ⟨u,z,s,y,hu,hs,he⟩ := improve N
  obtain ⟨a,ha,_⟩ := symbolic_square j hj sq t ht f htf hs he
  obtain ⟨b,hb⟩ := hN _ ⟨a,ha⟩
  exact ⟨u,hu,b+z, by rw [mul_add, ← hb, sub_add_cancel]⟩

end Saturation
end
end CharTwo.AstraSprint
