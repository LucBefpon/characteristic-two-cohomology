import CharTwo.SymbolHeight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Top coefficients and the cumulative height bound

Only the allowed highest weights are enumerated. A single functional
that is nonzero on every nonzero highest vector separates the top
projections. Its matrix coefficients in the indicated rows then
control the entire successive quotient, including nonsplit extensions.
-/
namespace CharTwo.Symbol
noncomputable section
set_option autoImplicit false

variable {K H Λ V : Type} [Field K] [Group H] [AddCommGroup V] [Module K V]

theorem rank_from_kernel {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Module.Finite K M] [Module.Finite K N]
    (f : V →ₗ[K] M) (j : f.ker →ₗ[K] N) (hj : Function.Injective j) :
    Module.Finite K V ∧ Module.finrank K V ≤ Module.finrank K N + Module.finrank K M := by
  let := Module.Finite.of_injective j hj
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have hf : Module.Finite K f.rangeRestrict.ker := by rw [LinearMap.ker_rangeRestrict]; infer_instance
  let := Module.Finite.of_exact (f := f.rangeRestrict.ker.subtype) (g := f.rangeRestrict)
    (LinearMap.exact_subtype_ker_map f.rangeRestrict) hs
  refine ⟨inferInstance, ?_⟩
  rw [← f.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add (LinearMap.finrank_le_finrank_of_injective hj) f.range.finrank_le

/-- The indexing starts with the zero submodule at stage zero. -/
def heightCut (n : ℕ) : ℤ := 2 * n - 2

@[simp] theorem heightCut_succ (n : ℕ) : heightCut (n+1) = 2*n := by
  unfold heightCut
  omega

/-- Allowed weights of even total height. -/
structure Rows (W : Weights K H Λ) where
  Index : ℕ → Type
  finite : ∀ n, Fintype (Index n)
  wt : ∀ n, Index n → Λ
  height : ∀ n i, W.ht (wt n i) = 2*n
  distinct : ∀ n, Function.Injective (wt n)

attribute [instance] Rows.finite

/-- The doubled characters in the diagonal action. -/
structure Doubled (W : Weights K H Λ) extends Rows W where
  half : ∀ n, Index n → Λ
  half_height : ∀ n i, W.ht (half n i) = n
  double : ∀ n i, ∀ t ∈ W.torus, W.χ (wt n i) t = W.χ (half n i) t ^ 2

namespace Weights.Split

variable {W : Weights K H Λ} {ρ : Action K H V} (d : W.Split ρ)

/-- The top weight projection tested by a functional at a variable point. -/
def matrix (e : V →ₗ[K] K) (i : Λ) : V →ₗ[K] H → K :=
  LinearMap.pi fun g => e.comp ((d.proj i).comp (ρ g⁻¹))

theorem matrix_apply (e : V →ₗ[K] K) (i : Λ) (x : V) (g : H) :
    d.matrix e i x g = e (d.proj i (ρ g⁻¹ x)) := rfl

theorem matrix_torus (e : V →ₗ[K] K) (i : Λ) (x : V) (g : H) {t : H}
    (ht : t ∈ W.torus) :
    d.matrix e i x (g*t⁻¹) = W.χ i t * d.matrix e i x g := by
  rw [matrix_apply, matrix_apply, mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp,
    d.torus_proj ht, map_smul, smul_eq_mul]

theorem matrix_lower (down : d.Lowers) (e : V →ₗ[K] K) {i : Λ} {x : V}
    (hx : x ∈ d.level (W.ht i)) (g : H) {u : H} (hu : u ∈ W.lower) :
    d.matrix e i x (g*u⁻¹) = d.matrix e i x g := by
  rw [matrix_apply, matrix_apply, mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp,
    d.lower_proj down (hx g⁻¹) hu rfl]

/-- A multiplicity-one criterion, on the actual highest vectors only. -/
structure Peaks (r : Rows W) (Y : Submodule K V) (e : V →ₗ[K] K) : Prop where
  stable : Stable ρ Y
  up : d.Raises
  test : ∀ i, ∀ x ∈ Y, x ≠ 0 → W.Highest ρ i x →
    e x ≠ 0 ∧ ∃ n j, i = r.wt n j

def layer (Y : Submodule K V) (n : ℕ) : Submodule K V := Y ⊓ d.level (heightCut n)

theorem mem_layer {Y : Submodule K V} {n : ℕ} {x : V} :
    x ∈ d.layer Y n ↔ x ∈ Y ∧ x ∈ d.level (heightCut n) := Iff.rfl

variable {d} {r : Rows W} {Y : Submodule K V} {e : V →ₗ[K] K}

namespace Peaks

variable (p : d.Peaks r Y e)
include p

theorem layer_zero : d.layer Y 0 = ⊥ := by
  by_contra hn
  have hs : Stable ρ (d.layer Y 0) :=
    fun g x hx => ⟨p.stable g x hx.1, d.level_stable _ g x hx.2⟩
  obtain ⟨i,x,hx,hne,hi⟩ := d.highest p.up hs (m := heightCut 0)
    (fun _ h => d.bound h.2) hn
  have h := d.height_le (d.bound hx.2) hi.1 hne
  obtain ⟨n,j,rfl⟩ := (p.test i x hx.1 hne hi).2
  rw [r.height, heightCut] at h
  omega

/-- A nonvanishing top projection identifies one of the enumerated rows. -/
theorem top {m : ℤ} {x : V} (hy : x ∈ Y) (hx : x ∈ d.level m) {i : Λ}
    (hi : W.ht i = m) (hne : d.proj i x ≠ 0) :
    e (d.proj i x) ≠ 0 ∧ ∃ n j, i = r.wt n j :=
  p.test i _ (d.proj_mem (fun t _ => p.stable t) hy i) hne (d.proj_highest p.up hx hi)

/-- The top coefficient vanishes on the preceding stage, and its joint
kernel is exactly that stage. This also discards the intervening odd height. -/
theorem rows_zero_iff {n : ℕ} {x : V} (hx : x ∈ d.layer Y (n+1)) :
    (∀ j, d.matrix e (r.wt n j) x = 0) ↔ x ∈ d.layer Y n := by
  have hlevel := hx.2
  rw [heightCut_succ] at hlevel
  constructor
  · intro hz
    have hodd : x ∈ d.level (2*n-1) := by
      intro g i hi
      by_cases hi' : 2*(n : ℤ) < W.ht i
      · exact hlevel g i hi'
      by_contra hne
      have hit : W.ht i = 2*n := by omega
      obtain ⟨hne',m,j,hij⟩ :=
        p.top (p.stable g _ hx.1) (d.level_stable _ g _ hlevel) hit hne
      have hh := (congrArg W.ht hij).trans (r.height _ _)
      have he : m = n := by omega
      subst m i
      have h := congrFun (hz j) g⁻¹
      rw [matrix_apply, inv_inv] at h
      exact hne' h
    refine ⟨hx.1, fun g i hi => ?_⟩
    by_cases hi' : 2*(n : ℤ)-1 < W.ht i
    · exact hodd g i hi'
    unfold heightCut at hi
    by_contra hne
    have hit : W.ht i = 2*n-1 := by omega
    obtain ⟨_,m,j,hij⟩ := p.top (p.stable g _ hx.1) (d.level_stable _ g _ hodd) hit hne
    have hh := (congrArg W.ht hij).trans (r.height _ _)
    omega
  · intro h j
    funext g
    rw [matrix_apply, h.2 g⁻¹ _ (by rw [r.height, heightCut]; omega), map_zero]
    rfl

omit p in
def row (d : W.Split ρ) (e : V →ₗ[K] K) (Y : Submodule K V)
    (r : Rows W) (n : ℕ) (i : r.Index n) : d.layer Y (n+1) →ₗ[K] H → K :=
  (d.matrix e (r.wt n i)).domRestrict (d.layer Y (n+1))

omit p in
def rows (d : W.Split ρ) (e : V →ₗ[K] K) (Y : Submodule K V) (r : Rows W) (n : ℕ) :
    d.layer Y (n+1) →ₗ[K] ∀ i, (row d e Y r n i).range :=
  LinearMap.pi fun i => (row d e Y r n i).rangeRestrict

theorem rows_ker (n : ℕ) (x : d.layer Y (n+1)) :
    x ∈ (rows d e Y r n).ker ↔ x.val ∈ d.layer Y n := by
  rw [← p.rows_zero_iff x.property, LinearMap.mem_ker]
  exact ⟨fun h j => congrArg Subtype.val (congrFun h j),
    fun h => funext fun i => Subtype.ext (h i)⟩

theorem step (n : ℕ) [Module.Finite K (d.layer Y n)]
    [∀ i, Module.Finite K (row d e Y r n i).range] :
    Module.Finite K (d.layer Y (n+1)) ∧
      Module.finrank K (d.layer Y (n+1)) ≤
        Module.finrank K (d.layer Y n) + ∑ i, Module.finrank K (row d e Y r n i).range := by
  let f := rows d e Y r n
  let j : f.ker →ₗ[K] d.layer Y n :=
    (((d.layer Y (n+1)).subtype).comp f.ker.subtype).codRestrict (d.layer Y n)
      fun x => (p.rows_ker n _).mp x.property
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : d.layer Y n => z.val) h))
  obtain ⟨hf,hr⟩ := rank_from_kernel f j hj
  rw [Module.finrank_pi_fintype] at hr
  exact ⟨hf,hr⟩

/-- The full cumulative height estimate. -/
theorem count (b : ∀ n, r.Index n → ℕ)
    (h : ∀ n i, Module.Finite K (row d e Y r n i).range ∧
      Module.finrank K (row d e Y r n i).range ≤ b n i) (n : ℕ) :
    Module.Finite K (d.layer Y n) ∧
      Module.finrank K (d.layer Y n) ≤ ∑ m ∈ Finset.range n, ∑ i, b m i := by
  induction n with
  | zero =>
    rw [p.layer_zero]
    exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    let := ih.1
    let : ∀ i, Module.Finite K (row d e Y r n i).range := fun i => (h n i).1
    obtain ⟨hf,hr⟩ := p.step n
    rw [Finset.sum_range_succ]
    exact ⟨hf, hr.trans (Nat.add_le_add ih.2 (Finset.sum_le_sum fun i _ => (h n i).2))⟩

end Peaks
end Weights.Split
end
end CharTwo.Symbol
