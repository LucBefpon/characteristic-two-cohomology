import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Separating coordinates with finite support

Start with a countable spanning sequence and a decreasing separated
filtration over a field. Each new independent vector can be distinguished
from its predecessors by a functional annihilating a sufficiently late
filtration step. This avoids choosing a globally adapted basis.
-/
namespace CharTwo.Family
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]


def initialSpan (K : Type*) [Field K] [Module K M] (v : ℕ → M) (n : ℕ) : Submodule K M :=
  Submodule.span K (v '' (Finset.range n : Set ℕ))

variable (v : ℕ → M) (U : ℕ → Submodule K M)

theorem initial_mono : Monotone (initialSpan K v) :=
  fun _ _ h => Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono h)))

theorem initial_mem (i : ℕ) : v i ∈ initialSpan K v (i+1) :=
  Submodule.subset_span ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self i),rfl⟩

theorem initial_succ (i : ℕ) (x : M) :
    x ∈ initialSpan K v (i+1) ↔ ∃ a : K, ∃ z ∈ initialSpan K v i, x = a • v i + z := by
  unfold initialSpan
  rw [Finset.range_add_one,Finset.coe_insert,Set.image_insert_eq,Submodule.mem_span_insert]

theorem truncate (down : Antitone U) (sep : ∀ x, (∀ i, x ∈ U i) → x = 0)
    (L : Submodule K M) [Module.Finite K L] : ∃ n, ∀ x ∈ L, x ∈ U n → x = 0 := by
  let T : ℕ →o (Submodule K L)ᵒᵈ :=
    ⟨fun n => (U n).comap L.subtype,fun _ _ h => Submodule.comap_mono (down h)⟩
  obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes T
  refine ⟨n,fun x hx hu => sep x fun i => ?_⟩
  rcases le_total i n with hi|hi
  · exact down hi hu
  have he : (U n).comap L.subtype = (U i).comap L.subtype := hn i hi
  change (⟨x,hx⟩ : L) ∈ (U i).comap L.subtype
  rw [← he]
  exact hu

theorem coordinate (down : Antitone U) (sep : ∀ x, (∀ i, x ∈ U i) → x = 0) (i : ℕ) :
    ∃ (q : ℕ) (f : M →ₗ[K] K), (∀ x ∈ U q, f x = 0) ∧
      (∀ x ∈ initialSpan K v i, f x = 0) ∧ (v i ∉ initialSpan K v i → f (v i) ≠ 0) := by
  classical
  by_cases h : v i ∈ initialSpan K v i
  · exact ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,fun he => (he h).elim⟩
  let : Module.Finite K (initialSpan K v (i+1)) :=
    Module.Finite.span_of_finite K ((Finset.range _).finite_toSet.image _)
  obtain ⟨q,hq⟩ := truncate U down sep (initialSpan K v (i+1))
  have hn : v i ∉ initialSpan K v i ⊔ U q := by
    intro hm
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hm
    have hmem : b ∈ initialSpan K v (i+1) := by
      rw [eq_sub_of_add_eq' he]
      exact Submodule.sub_mem _ (initial_mem v i) (initial_mono v (Nat.le_succ i) ha)
    rw [hq b hmem hb,add_zero] at he
    exact h (he ▸ ha)
  obtain ⟨f,hf,hg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have kill : ∀ x ∈ initialSpan K v i ⊔ U q, f x = 0 := by
    intro x hx
    have hmem : f x ∈ Submodule.map f (initialSpan K v i ⊔ U q) := ⟨x,hx,rfl⟩
    rwa [hg,Submodule.mem_bot] at hmem
  exact ⟨q,f,fun x hx => kill x (Submodule.mem_sup_right hx),
    fun x hx => kill x (Submodule.mem_sup_left hx),fun _ => hf⟩

structure Coordinates (U : ℕ → Submodule K M) where
  q : ℕ → ℕ
  f : ℕ → M →ₗ[K] K
  vanishes : ∀ i x, x ∈ U (q i) → f i x = 0
  finite : ∀ x, ∃ n, ∀ i, n ≤ i → f i x = 0
  separates : ∀ x, (∀ i, f i x = 0) → x = 0

theorem coordinates (down : Antitone U) (sep : ∀ x, (∀ i, x ∈ U i) → x = 0)
    (exhaust : ∀ x, ∃ n, x ∈ initialSpan K v n) : Nonempty (Coordinates U) := by
  classical
  choose q f hv hk hn using coordinate v U down sep
  refine ⟨q,f,hv,?_,?_⟩
  · intro x
    obtain ⟨n,hx⟩ := exhaust x
    exact ⟨n,fun i hi => hk i x (initial_mono v hi hx)⟩
  · intro x hx
    obtain ⟨n,hnx⟩ := exhaust x
    induction n with
    | zero => simpa only [initialSpan,Finset.range_zero,Finset.coe_empty,Set.image_empty,
        Submodule.span_empty,Submodule.mem_bot] using hnx
    | succ n ih =>
      apply ih
      obtain ⟨a,z,hz,he⟩ := (initial_succ v n x).mp hnx
      by_cases hm : v n ∈ initialSpan K v n
      · rw [he]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ hm) hz
      have he' := hx n
      rw [he,map_add,hk n z hz,add_zero,map_smul,smul_eq_mul] at he'
      rw [he,(mul_eq_zero.mp he').resolve_right (hn n hm),zero_smul,zero_add]
      exact hz

end
end CharTwo.Family
