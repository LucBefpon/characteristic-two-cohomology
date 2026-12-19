import CharTwo.BarGradedIterated

/-!
# A finite stage of a separated filtration

When every symbol of a subspace lands in a subspace of the same finite
dimension, all the permitted symbols occur. The auxiliary choices of linear
extensions serve only in the dimension argument. The resulting equalities
concern the original maps on every filtration step.
-/

noncomputable section
namespace CharTwo.BiOrder
set_option autoImplicit false

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E]

structure OrderSymbols (P : ℕ → Submodule K V) (D : ℕ → Submodule K E) where
  first : P 0 = ⊤
  down : Antitone P
  separated : ∀ x : V, (∀ i, x ∈ P i) → x = 0
  symbol : ∀ i, P i →ₗ[K] E
  kernel : ∀ i (x : P i), symbol i x = 0 ↔ x.val ∈ P (i+1)
  graded : ∀ i (x : P i), symbol i x ∈ D i
  proj : ℕ → E →+ E
  same : ∀ i y, y ∈ D i → proj i y = y
  other : ∀ i j, j ≠ i → ∀ y, y ∈ D j → proj i y = 0

namespace OrderSymbols
variable {P : ℕ → Submodule K V} {D : ℕ → Submodule K E}
  (s : OrderSymbols P D) (M : Submodule K V) (N : Submodule K E)

def image (i : ℕ) : Submodule K E := (M.comap (P i).subtype).map (s.symbol i)

theorem mem_image (i : ℕ) (y : E) :
    y ∈ s.image M i ↔ ∃ x : P i, x.val ∈ M ∧ s.symbol i x = y := Iff.rfl

theorem image_le (i : ℕ) : s.image M i ≤ D i := by
  rintro y ⟨x,_,rfl⟩
  exact s.graded i x

include s in
theorem truncate [Module.Finite K M] : ∃ k, ∀ x ∈ M, x ∈ P k → x = 0 := by
  let T : ℕ →o (Submodule K M)ᵒᵈ :=
    ⟨fun n => (P n).comap M.subtype,fun _ _ h => Submodule.comap_mono (s.down h)⟩
  obtain ⟨k,hk⟩ := IsArtinian.monotone_stabilizes T
  refine ⟨k,fun x hx hp => s.separated x fun i => ?_⟩
  rcases le_total i k with hi|hi
  · exact s.down hi hp
  have he : (P k).comap M.subtype = (P i).comap M.subtype := hk i hi
  change (⟨x,hx⟩ : M) ∈ (P i).comap M.subtype
  rw [← he]
  exact hp

private theorem extend (i : ℕ) :
    ∃ f : M →ₗ[K] E, (∀ x, f x ∈ s.image M i) ∧
      ∀ x : M, ∀ hx : x.val ∈ P i, f x = s.symbol i ⟨x.val,hx⟩ := by
  let S := (P i).comap M.subtype
  let l := M.subtype.comp S.subtype
  let t := l.codRestrict (P i) fun x => x.property
  let u := ((s.symbol i).comp t).codRestrict (s.image M i)
    fun x => ⟨t x,x.val.property,rfl⟩
  obtain ⟨g,hg⟩ := u.exists_extend
  exact ⟨(s.image M i).subtype.comp g,fun x => (g x).property,
    fun x hx => congrArg Subtype.val (LinearMap.congr_fun hg (⟨x,hx⟩ : S))⟩

/-- The image of the associated graded and each of its graded pieces. -/
theorem full [Module.Finite K M] [Module.Finite K N]
    (hd : Module.finrank K M = Module.finrank K N)
    (h : ∀ i, s.image M i ≤ N) :
    (⨆ i, s.image M i) = N ∧ ∀ i, s.image M i = D i ⊓ N := by
  obtain ⟨k,hk⟩ := s.truncate M
  choose f hf he using s.extend M
  let L := ∑ i ∈ Finset.range k, f i
  have hl (x : M) (i : ℕ) : s.proj i (L x) = if i < k then f i x else 0 := by
    dsimp only [L]
    rw [LinearMap.sum_apply,map_sum]
    have off (j : ℕ) (_ : j ∈ Finset.range k) (hj : j ≠ i) : s.proj i (f j x) = 0 :=
      s.other i j hj _ (s.image_le M j (hf j x))
    split
    · next hi =>
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) off]
      exact s.same i _ (s.image_le M i (hf i x))
    · next hi =>
      exact Finset.sum_eq_zero fun j hj => off j hj (fun e => hi (e ▸ Finset.mem_range.mp hj))
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hmem (i : ℕ) (hi : i ≤ k) : x.val ∈ P i := by
      induction i with
      | zero => rw [s.first]; exact Submodule.mem_top
      | succ i ih =>
        have hg := hl x i
        rw [hx,map_zero,ite_eq_left (show i < k by omega),he i x (ih (by omega))] at hg
        exact (s.kernel _ _).mp hg.symm
    exact Subtype.ext (hk _ x.property (hmem k le_rfl))
  have hsub : LinearMap.range L ≤ ⨆ i, s.image M i := by
    rintro _ ⟨x,rfl⟩
    dsimp only [L]
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (hf i x)
  have hle := iSup_le h
  have hr := Submodule.eq_of_le_of_finrank_le (hsub.trans hle)
    (hd.symm.trans (LinearEquiv.ofInjective L hinj).finrank_eq).le
  refine ⟨le_antisymm hle (hr ▸ hsub),fun i =>
    le_antisymm (le_inf (s.image_le M i) (h i)) ?_⟩
  rintro y ⟨hy,hN⟩
  obtain ⟨x,rfl⟩ := (show y ∈ LinearMap.range L by rwa [hr])
  rw [← s.same i _ hy,hl]
  split
  · exact hf i x
  · exact Submodule.zero_mem _

end OrderSymbols
end CharTwo.BiOrder
