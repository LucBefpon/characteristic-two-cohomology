import CharTwo.Torus

/-! # The character lattice of the embedded torus -/
namespace CharTwo
noncomputable section
set_option autoImplicit false
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
  {r : ℕ} [Infinite K]

namespace Lattice

/-- Linear independence of Laurent monomials with vector coefficients. -/
theorem coefficient_zero (S : Finset (Lattice r)) (x : Lattice r → V)
    (h : ∀ t : TorusPoints K r, ∑ i ∈ S, (character i t : K) • x i = 0)
    (i : Lattice r) (hi : i ∈ S) : x i = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases hj : ∃ j ∈ S, j ≠ i
    · obtain ⟨j, hj, ne⟩ := hj
      obtain ⟨u, hu⟩ := separate (K := K) ne.symm
      let y := fun a : Lattice r => (character a u : K) • x a - (character j u : K) • x a
      have hz (t : TorusPoints K r) :
          ∑ a ∈ S.erase j, (character a t : K) • y a = 0 := by
        have he (a : Lattice r) : (character a t : K) • y a =
            (character a (t*u) : K) • x a -
            (character j u : K) • ((character a t : K) • x a) := by
          rw [character_mul, Units.val_mul, mul_smul]
          exact (smul_sub _ _ _).trans
            (congrArg ((character a t : K) • ((character a u : K) • x a) - ·)
              (smul_comm _ _ _))
        have hjz : (character j t : K) • y j = 0 := by simp [y]
        conv_lhs => rw [← add_zero (∑ a ∈ S.erase j, (character a t : K) • y a), ← hjz,
          Finset.sum_erase_add _ _ hj]
        simp only [he, Finset.sum_sub_distrib, ← Finset.smul_sum, h, smul_zero, sub_zero]
      have he := ih (S.erase j) (Finset.erase_ssubset hj) y hz (Finset.mem_erase.mpr ⟨ne.symm, hi⟩)
      change (character i u : K) • x i - (character j u : K) • x i = 0 at he
      rw [← sub_smul] at he
      exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr fun h => hu (Units.ext h))
    · have he := h 1
      rw [Finset.sum_eq_single i] at he
      · simpa only [character_one, Units.val_one, one_smul] using he
      · exact fun j hj' hn => (hj ⟨j, hj', hn⟩).elim
      · exact fun hn => (hn hi).elim

theorem coefficient_eq (S : Finset (Lattice r)) (x y : Lattice r → V)
    (h : ∀ t : TorusPoints K r, ∑ i ∈ S, (character i t : K) • x i =
      ∑ i ∈ S, (character i t : K) • y i)
    (i : Lattice r) (hi : i ∈ S) : x i = y i := by
  apply sub_eq_zero.mp
  apply coefficient_zero (K := K) S (fun a => x a - y a) _ i hi
  intro t
  simp only [smul_sub, Finset.sum_sub_distrib, h, sub_self]

end Lattice

namespace AffineGroup.Torus
open CharTwo.Lattice
variable {G : AffineGroup K A} (T : G.Torus r)

/-- Every regular multiplicative character of the actual subgroup has
exactly one integral weight in the chosen coordinates. -/
theorem characters (f : TorusPoints K r →* Kˣ) (hf : ∃ a : A, ∀ t, (T.τ t).eval a = (f t : K)) :
    ∃! i : Lattice r, ∀ t, f t = character i t := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨S, c, h⟩ := T.regular a
  have eq (t : TorusPoints K r) : ∑ i ∈ S, (character i t : K) • c i = (f t : K) := by
    rw [← ha, h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨i, hi, hc⟩ : ∃ i ∈ S, c i ≠ 0 := by
    by_contra! hz
    have he := eq 1
    rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi, smul_zero]), map_one, Units.val_one] at he
    exact zero_ne_one he
  have hi' (t : TorusPoints K r) : f t = character i t := by
    apply Units.ext
    apply mul_right_cancel₀ hc
    exact coefficient_eq S (fun j => (f t : K) * c j)
      (fun j => (character j t : K) * c j) (fun u => by
        calc
          _ = (f t : K) * ∑ j ∈ S, (character j u : K) • c j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
          _ = ↑(f (u*t)) := by rw [eq, map_mul, Units.val_mul, mul_comm]
          _ = _ := by
            rw [← eq]
            exact Finset.sum_congr rfl fun j _ => by
              rw [character_mul, Units.val_mul, mul_smul]; rfl) i hi
  refine ⟨i, hi', fun j hj => ?_⟩
  by_contra he
  obtain ⟨t, ht⟩ := Lattice.separate (K := K) he
  exact ht ((hj t).symm.trans (hi' t))

end AffineGroup.Torus
end
end CharTwo
