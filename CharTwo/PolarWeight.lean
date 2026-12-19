import CharTwo.Lattice

/-!
# A positive weight separating all pure powers at once

For a finite family on distinct positive rays, sum the absolute values
of integral linear forms vanishing on each ray in turn. Subtract that
convex function from a sufficiently large multiple of height. Among
products with a given weight on one of these rays, only the pure power
has maximal value.
-/
namespace CharTwo.Polar
noncomputable section
set_option autoImplicit false
variable {r : ℕ} {ι : Type} [Fintype ι]

def weight (a : ι → Lattice r) (u : ι →₀ ℕ) : Lattice r :=
  ∑ i, (u i : ℤ) • a i

def degree (w : ι → ℤ) (u : ι →₀ ℕ) : ℤ := ∑ i, (u i : ℤ) * w i

theorem degree_add (w : ι → ℤ) (u v : ι →₀ ℕ) :
    degree w (u+v) = degree w u + degree w v := by
  simp only [degree,Finsupp.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib]

theorem degree_nonneg {w : ι → ℤ} (hp : ∀ i, 0 < w i) (u : ι →₀ ℕ) :
    0 ≤ degree w u :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (Int.natCast_nonneg _) (hp i).le)

theorem degree_single (w : ι → ℤ) (i : ι) (n : ℕ) :
    degree w (Finsupp.single i n) = (n : ℤ) * w i := by
  classical
  rw [degree,Finset.sum_eq_single i,Finsupp.single_eq_same]
  · intro j _ hn
    rw [Finsupp.single_eq_of_ne hn,Nat.cast_zero,zero_mul]
  · simp

theorem weight_single (a : ι → Lattice r) (i : ι) (n : ℕ) :
    weight a (Finsupp.single i n) = (n : ℤ) • a i := by
  classical
  rw [weight,Finset.sum_eq_single i,Finsupp.single_eq_same]
  · intro j _ hn
    rw [Finsupp.single_eq_of_ne hn,Nat.cast_zero,zero_smul]
  · simp

def area (h : Lattice r →ₗ[ℤ] ℤ) (x : Lattice r) (j : Fin r) : Lattice r →ₗ[ℤ] ℤ where
  toFun y := h x * y j - h y * x j
  map_add' y z := by rw [Pi.add_apply,map_add];ring
  map_smul' a y := by
    rw [Pi.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,RingHom.id_apply,smul_eq_mul]
    ring

def cost (a : ι → Lattice r) (h : Lattice r →ₗ[ℤ] ℤ) (x : Lattice r) : ℤ :=
  ∑ i, ∑ j, |area h (a i) j x|

def scale (a : ι → Lattice r) (h : Lattice r →ₗ[ℤ] ℤ) : ℤ :=
  1 + ∑ i, cost a h (a i)

def order (a : ι → Lattice r) (h : Lattice r →ₗ[ℤ] ℤ) (i : ι) : ℤ :=
  scale a h * h (a i) - cost a h (a i)

variable {a : ι → Lattice r} {h : Lattice r →ₗ[ℤ] ℤ}

structure Directions (a : ι → Lattice r) (h : Lattice r →ₗ[ℤ] ℤ) : Prop where
  pos : ∀ i, 0 < h (a i)
  distinct : ∀ i j, h (a i) • a j = h (a j) • a i → i = j

theorem cost_nonneg (a : ι → Lattice r) (h : Lattice r →ₗ[ℤ] ℤ) (x : Lattice r) :
    0 ≤ cost a h x :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem Directions.positive (D : Directions a h) (i : ι) : 0 < order a h i := by
  have hc : cost a h (a i) < scale a h := by
    have hi := Finset.single_le_sum (f := fun j => cost a h (a j))
      (fun _ _ => cost_nonneg _ _ _) (Finset.mem_univ i)
    unfold scale
    omega
  exact sub_pos.mpr (hc.trans_le (le_mul_of_one_le_right
    ((cost_nonneg _ _ _).trans hc.le) (D.pos i)))

theorem linear_weight (f : Lattice r →ₗ[ℤ] ℤ) (u : ι →₀ ℕ) :
    f (weight a u) = ∑ i, (u i : ℤ) * f (a i) := by
  simp only [weight,map_sum,map_smul,smul_eq_mul]

theorem cost_bound (h : Lattice r →ₗ[ℤ] ℤ) (a : ι → Lattice r) (u : ι →₀ ℕ)
    (j : ι) (k : Fin r) :
    |area h (a j) k (weight a u)| ≤ ∑ i, (u i : ℤ) * |area h (a j) k (a i)| := by
  rw [linear_weight]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl (fun _ _ => by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]))

theorem cost_scale (h : Lattice r →ₗ[ℤ] ℤ) (a : ι → Lattice r) (x : Lattice r) (n : ℕ) :
    cost a h ((n : ℤ) • x) = n * cost a h x := by
  simp only [cost,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Finset.mul_sum]

theorem Directions.strict (D : Directions a h) {i j : ι} (hn : i ≠ j) {u : ι →₀ ℕ}
    (hu : u j ≠ 0) {n : ℕ} (he : weight a u = (n : ℤ) • a i) :
    (n : ℤ) * cost a h (a i) < ∑ b, (u b : ℤ) * cost a h (a b) := by
  have hk : ∃ k, area h (a i) k (a j) ≠ 0 := by
    by_contra! hz
    apply hn
    apply D.distinct
    funext k
    exact sub_eq_zero.mp (hz k)
  obtain ⟨k,hk⟩ := hk
  rw [← cost_scale,← he]
  unfold cost
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_lt_sum
  · intro b _
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun l _ => cost_bound h a u b l
  refine ⟨i,Finset.mem_univ _,?_⟩
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  apply Finset.sum_lt_sum (fun l _ => cost_bound h a u i l)
  refine ⟨k,Finset.mem_univ _,?_⟩
  have h0 : area h (a i) k (a i) = 0 := sub_self _
  rw [he,map_smul,h0,smul_zero,abs_zero]
  exact Finset.sum_pos' (fun _ _ => mul_nonneg (Int.natCast_nonneg _) (abs_nonneg _))
    ⟨j,Finset.mem_univ _,mul_pos (by omega) (abs_pos.mpr hk)⟩

theorem Directions.lower (D : Directions a h) {i : ι} {u : ι →₀ ℕ} {n : ℕ}
    (he : weight a u = (n : ℤ) • a i) (hne : u ≠ Finsupp.single i n) :
    degree (order a h) u < (n : ℤ) * order a h i := by
  classical
  have hj : ∃ j, i ≠ j ∧ u j ≠ 0 := by
    by_contra! hn
    have hu : u = Finsupp.single i (u i) := by
      ext j
      by_cases hji : j = i
      · rw [hji,Finsupp.single_eq_same]
      rw [Finsupp.single_eq_of_ne hji,hn j (Ne.symm hji)]
    apply hne
    have hs : (u i : ℤ) * h (a i) = (n : ℤ) * h (a i) := by
      have hf := congrArg h ((congrArg (weight a) hu.symm).trans he)
      rwa [weight_single,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hf
    have hx := mul_right_cancel₀ (D.pos i).ne' hs
    exact hu.trans (congrArg _ (Nat.cast_injective (R := ℤ) hx))
  obtain ⟨j,hij,hj⟩ := hj
  have hs := D.strict hij hj he
  have hh : (∑ b, (u b : ℤ) * (scale a h * h (a b))) = (n : ℤ) * (scale a h * h (a i)) := by
    simp only [mul_left_comm _ (scale a h),← Finset.mul_sum,← linear_weight,he,map_smul,smul_eq_mul]
  simp only [degree,order,mul_sub,Finset.sum_sub_distrib,hh]
  exact sub_lt_sub_left hs _

end
end CharTwo.Polar
