import CharTwo.SymbolWeights

/-!
# Height filtration and highest-weight detection

At the maximal occurring height the raising operators fix every weight
vector. The same proof works modulo a submodule and uses only a bound
on the heights in the ambient space. The opposite unipotent subgroup
acts trivially on the top projections, yielding the transformation law
for the matrix coefficients in the hull.
-/

namespace CharTwo.Symbol.Weights.Split
noncomputable section
set_option autoImplicit false

variable {K H Λ V M : Type} [Field K] [Group H] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] {W : Weights K H Λ} {ρ : Action K H V} {π : Action K H M}
  (d : W.Split ρ)

/-- Raising and lowering operators, formulated only on eigenvectors. -/
def Raises : Prop :=
  ∀ u ∈ W.upper, ∀ i (x : V), x ∈ W.eig ρ i → ∀ j, W.ht j ≤ W.ht i →
    d.proj j (ρ u x - x) = 0

def Lowers : Prop :=
  ∀ u ∈ W.lower, ∀ i (x : V), x ∈ W.eig ρ i → ∀ j, W.ht i ≤ W.ht j →
    d.proj j (ρ u x - x) = 0

/-- All weights occurring in this vector have height at most m. -/
def Bound (m : ℤ) (x : V) : Prop := ∀ i, m < W.ht i → d.proj i x = 0

/-- The largest invariant subspace satisfying the indicated bound. -/
def level (m : ℤ) : Submodule K V where
  carrier := {x | ∀ g, d.Bound m (ρ g x)}
  zero_mem' := by intro _ _ _; rw [map_zero, map_zero]
  add_mem' := by
    intro x y hx hy g i hi
    rw [map_add, map_add, hx g i hi, hy g i hi, add_zero]
  smul_mem' := by
    intro a x hx g i hi
    rw [map_smul, map_smul, hx g i hi, smul_zero]

theorem mem_level {m : ℤ} {x : V} : x ∈ d.level m ↔ ∀ g, d.Bound m (ρ g x) := Iff.rfl

theorem bound {m : ℤ} {x : V} (hx : x ∈ d.level m) : d.Bound m x := by
  have h := (d.mem_level.mp hx) 1
  rwa [map_one, one_apply_eq_self] at h

theorem level_stable (m : ℤ) : Stable ρ (d.level m) := by
  intro g x hx h
  rw [← mul_apply_eq_comp, ← map_mul]
  exact hx _

theorem level_mono : Monotone d.level := by
  intro m n h x hx g i hi
  exact hx g i (h.trans_lt hi)

theorem level_maximal {m : ℤ} {S : Submodule K V} (hs : Stable ρ S)
    (hb : ∀ x ∈ S, d.Bound m x) : S ≤ d.level m :=
  fun x hx g => hb _ (hs g x hx)

theorem level_map (d' : W.Split π) (f : V →ₗ[K] M)
    (hf : ∀ g x, f (ρ g x) = π g (f x))
    {m : ℤ} {x : V} (hx : x ∈ d.level m) : f x ∈ d'.level m := by
  intro g i hi
  rw [← hf, ← d.natural d' f (fun t _ => hf t), hx g i hi, map_zero]

theorem bound_single {m : ℤ} {x : V} {i : Λ} (hx : x ∈ W.eig ρ i)
    (hi : W.ht i ≤ m) : d.Bound m x :=
  fun _ hj => d.proj_other (by intro he; subst i; omega) hx

theorem height_le {m : ℤ} {x : V} (hb : d.Bound m x) {i : Λ} (hx : x ∈ W.eig ρ i)
    (hn : x ≠ 0) : W.ht i ≤ m := by
  by_contra! h
  exact hn ((d.proj_same hx).symm.trans (hb i h))

theorem proj_highest (up : d.Raises) {m : ℤ} {x : V} (hx : x ∈ d.level m)
    {i : Λ} (hi : W.ht i = m) : W.Highest ρ i (d.proj i x) := by
  have hx' := d.proj_mem (S := d.level m) (fun t _ => d.level_stable m t) hx i
  refine ⟨d.weight_proj _ _, fun u hu => sub_eq_zero.mp (d.zero_of_proj fun j => ?_)⟩
  rcases le_or_gt (W.ht j) (W.ht i) with h | h
  · exact up u hu i _ (d.weight_proj _ _) j h
  · exact d.bound ((d.level m).sub_mem (d.level_stable m u _ hx') hx') j (hi ▸ h)

theorem lower_proj (down : d.Lowers) {m : ℤ} {x : V} (hb : d.Bound m x)
    {u : H} (hu : u ∈ W.lower) {i : Λ} (hi : W.ht i = m) :
    d.proj i (ρ u x) = d.proj i x := by
  rw [← d.sum_proj x, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases le_or_gt (W.ht j) m with h | h
  · have he := down u hu j _ (d.weight_proj j x) i (hi.symm ▸ h)
    rwa [map_sub, sub_eq_zero] at he
  · rw [hb j h, map_zero]

theorem component_outside {S T : Submodule K V} (hs : Stable ρ S) {x : V}
    (hx : x ∈ S) (hn : x ∉ T) :
    ∃ i, d.proj i x ∈ S ∧ d.proj i x ∉ T := by
  by_contra! he
  apply hn
  rw [← d.sum_proj x]
  exact T.sum_mem fun i _ => he i (d.proj_mem (fun t _ => hs t) hx i)

/-- A maximal weight of any nonzero subquotient supplies an upper-fixed
vector modulo the lower subspace. No semisimplicity of the group action
or exactness of an invariants functor is assumed. -/
theorem highest_mod (up : d.Raises) {m : ℤ} {S T : Submodule K V} (hs : Stable ρ S)
    (hb : ∀ x ∈ S, d.Bound m x) (hn : ¬S ≤ T) :
    ∃ i, ∃ x ∈ S, x ∉ T ∧ x ∈ W.eig ρ i ∧ ∀ u ∈ W.upper, ρ u x - x ∈ T := by
  classical
  let good (n : ℕ) := ∃ i, ∃ x ∈ S, x ∉ T ∧ x ∈ W.eig ρ i ∧ m - W.ht i = (n : ℤ)
  have ex : ∃ n, good n := by
    obtain ⟨x, hx, hnx⟩ := Set.not_subset.mp (show ¬(S : Set V) ⊆ T from hn)
    obtain ⟨i, hi, hni⟩ := d.component_outside hs hx hnx
    have hle := d.height_le (hb _ hi) (d.weight_proj i x) (fun h => hni (h ▸ T.zero_mem))
    exact ⟨(m-W.ht i).toNat, i, _, hi, hni, d.weight_proj _ _, by omega⟩
  obtain ⟨i, x, hx, hnx, hix, hi⟩ := Nat.find_spec ex
  refine ⟨i, x, hx, hnx, hix, fun u hu => ?_⟩
  by_contra hy
  obtain ⟨j, hj, hnj⟩ := d.component_outside hs (S.sub_mem (hs u _ hx) hx) hy
  have hne : d.proj j (ρ u x - x) ≠ 0 := fun h => hnj (h ▸ T.zero_mem)
  have hlt : W.ht i < W.ht j := lt_of_not_ge fun h => hne (up u hu i x hix j h)
  have hle := d.height_le (hb _ hj) (d.weight_proj _ _) hne
  exact Nat.find_min ex (show (m-W.ht j).toNat < Nat.find ex by omega)
    ⟨j, _, hj, hnj, d.weight_proj _ _, by omega⟩

theorem highest (up : d.Raises) {m : ℤ} {S : Submodule K V} (hs : Stable ρ S)
    (hb : ∀ x ∈ S, d.Bound m x) (hn : S ≠ ⊥) :
    ∃ i, ∃ x ∈ S, x ≠ 0 ∧ W.Highest ρ i x := by
  obtain ⟨i, x, hx, hn, hix, hu⟩ :=
    d.highest_mod up hs hb (T := ⊥) (fun h => hn (bot_unique h))
  exact ⟨i,x,hx,hn,hix,fun u h => sub_eq_zero.mp (hu u h)⟩

end
end CharTwo.Symbol.Weights.Split
