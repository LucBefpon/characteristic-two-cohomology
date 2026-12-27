import CharTwo.SymbolLift
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite-dimensional comparison through a separated filtration

For a finite-dimensional subspace `L` of the filtered ring, any space
containing its symbols has dimension at least `dim L`. A first nonzero
homogeneous layer and rank-nullity give an induction on dimension. The
ambient filtered ring and the individual filtration levels can have
infinite dimension.
-/

namespace CharTwo.Symbol
open Module
set_option autoImplicit false
noncomputable section

variable {K A S : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup S] [Module K S]
  {W : ℕ → Ideal A} [Filtration W]

theorem term_reindex {p q : ℕ} (h : p = q) {x : A} (hp : x ∈ W p) (hq : x ∈ W q) :
    term W p x hp = term W q x hq := by subst q; rfl

theorem term_smul {n : ℕ} {x : A} (hx : x ∈ W n) (c : K) (hc : c • x ∈ W n) :
    c • term W n x hx = term W n (c • x) hc := by
  rw [Algebra.smul_def, gr_algebraMap, term_mul]
  have hmem : algebraMap K A c * x ∈ W n := (W n).mul_mem_left _ hx
  rw [term_reindex (Nat.zero_add _) _ hmem]
  exact term_congr W (Algebra.smul_def _ _).symm

variable (K) (W)

def projectionLinear (n : ℕ) : Gr W →ₗ[K] Gr W where
  __ := proj W n
  map_smul' c x := by
    change proj W n (c • x) = c • proj W n x
    induction x using gr_induction W with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | hom i a ha =>
      have hc : c • a ∈ W i := by
        rw [Algebra.smul_def]
        exact (W i).mul_mem_left _ ha
      rw [term_smul ha c hc, proj_term, proj_term]
      split
      · exact (term_smul ha c hc).symm
      · rw [smul_zero]

variable {K} {W}

/-- The symbol map on a linear subspace of elements of order at least `q`. -/
def initialLinear {L : Type} [AddCommGroup L] [Module K L]
    (l : L →ₗ[K] A) (q : ℕ) (h : ∀ x, l x ∈ W q) : L →ₗ[K] Gr W where
  toFun x := term W q (l x) (h x)
  map_add' x y := by rw [term_add]; exact term_congr _ (map_add _ _ _)
  map_smul' c x := by
    have hc : c • l x ∈ W q := (map_smul l c x) ▸ h (c • x)
    change term W q (l (c • x)) _ = c • term W q (l x) _
    rw [term_smul _ _ hc]
    exact term_congr W (map_smul _ _ _)

private theorem rank_bound_aux (K : Type) [Field K] [Algebra K A]
    (sep : ∀ x, (∀ n, x ∈ W n) → x = 0) (b : ℕ) :
    ∀ (L M : Type) [AddCommGroup L] [AddCommGroup M] [Module K L] [Module K M]
      [FiniteDimensional K L] [FiniteDimensional K M],
      ∀ (l : L →ₗ[K] A) (w : M →ₗ[K] Gr W), Function.Injective l →
      (∀ n x hx, term W n (l x) hx ∈ w.range) →
      finrank K L ≤ b → finrank K L ≤ finrank K M := by
  classical
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro L M _ _ _ _ _ _ l w il contained hL
    by_cases hex : ∃ q x, l x ∉ W (q+1)
    · let q := Nat.find hex
      have hq : ∀ x, l x ∈ W q := by
        intro x
        cases he : q with
        | zero => exact mem_zero W _
        | succ n =>
          by_contra hc
          exact Nat.find_min hex (show n < q by omega) ⟨x, hc⟩
      let u := initialLinear l q hq
      let p := (projectionLinear K W q).comp w
      have hrange : u.range ≤ p.range := by
        rintro _ ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := contained q x (hq x)
        refine ⟨y, ?_⟩
        change proj W q (w y) = term W q (l x) (hq x)
        rw [hy, proj_term, ite_eq_left rfl]
      have hne : u ≠ 0 := by
        intro hu
        obtain ⟨x, hx⟩ := Nat.find_spec hex
        have hz : u x = 0 := by rw [hu]; rfl
        exact hx ((term_eq_zero_iff W (hq x)).mp hz)
      have hpos : finrank K u.range ≠ 0 := by
        intro hz
        exact hne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
      have hu := u.finrank_range_add_finrank_ker
      have hp := p.finrank_range_add_finrank_ker
      have hle := Submodule.finrank_mono hrange
      have hker : finrank K u.ker ≤ finrank K p.ker := by
        refine ih (finrank K u.ker) (by omega) u.ker p.ker
          (l.comp u.ker.subtype) (w.comp p.ker.subtype)
          (il.comp u.ker.subtype_injective) ?_ le_rfl
        intro n x hx
        change l x.val ∈ W n at hx
        obtain ⟨y, hy⟩ := contained n x.val hx
        have hyp : y ∈ p.ker := by
          change proj W q (w y) = 0
          rw [hy, proj_term]
          split
          · next he =>
            subst n
            exact x.property
          · rfl
        exact ⟨⟨y, hyp⟩, hy⟩
      omega
    · have hz : l = 0 := by
        apply LinearMap.ext
        intro x
        apply sep
        intro n
        cases n with
        | zero => exact mem_zero W _
        | succ n => exact by_contra fun hn => hex ⟨n, x, hn⟩
      have hr := LinearMap.finrank_range_of_inj il
      rw [hz, LinearMap.range_zero, finrank_bot] at hr
      exact hr ▸ Nat.zero_le _

theorem rank_bound (sep : ∀ x, (∀ n, x ∈ W n) → x = 0)
    (L : Submodule K A) (U : Submodule K (Gr W))
    [FiniteDimensional K L] [FiniteDimensional K U]
    (contained : ∀ n x, x ∈ L → ∀ hx, term W n x hx ∈ U) :
    finrank K L ≤ finrank K U :=
  rank_bound_aux K sep (finrank K L) L U L.subtype U.subtype L.subtype_injective
    (fun n x hx => ⟨⟨_, contained n x.val x.property hx⟩, rfl⟩) le_rfl

/-- The finite-layer squeeze. The upper bound and compatibility of the
layers are separate from the dimension comparison proved here. -/
theorem layer_surjective (sep : ∀ x, (∀ n, x ∈ W n) → x = 0)
    (f : Gr W →ₗ[K] S) (inj : Function.Injective f)
    (L : Submodule K A) (U : Submodule K S)
    [FiniteDimensional K L] [FiniteDimensional K U]
    (contained : ∀ n x, x ∈ L → ∀ hx, f (term W n x hx) ∈ U)
    (upper : finrank K U ≤ finrank K L) : U ≤ f.range := by
  let Y := U.comap f
  let g : Y →ₗ[K] U := f.restrict (fun _ h => h)
  have ig : Function.Injective g := by
    intro a b h
    exact Subtype.ext (inj (congrArg Subtype.val h))
  let : FiniteDimensional K Y := FiniteDimensional.of_injective g ig
  have hle := rank_bound sep L Y contained
  have hr : g.range = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, LinearMap.finrank_range_of_inj ig]
    exact upper.trans hle
  intro x hx
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp hr ⟨x, hx⟩
  exact ⟨y.val, congrArg Subtype.val hy⟩

end
end CharTwo.Symbol
