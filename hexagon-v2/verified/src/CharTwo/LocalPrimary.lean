import CharTwo.VertexTorusCriteria
import CharTwo.VertexUnipotent

/-!
# Primary decomposition in characteristic two

A single power, independent of the endomorphism, has a spanning set
of eigenvectors. The proof stabilizes the image of each shifted map
and proceeds by induction inside the proper image.
-/

namespace CharTwo.Symbol
open Module.End
noncomputable section
set_option autoImplicit false

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

private theorem on_image (g : Module.End K V) (W : Submodule K V) [Module.Finite K W]
    (hs : ∀ x ∈ W, g x ∈ W) (n : ℕ) (hn : Module.finrank K W ≤ n) (v : V) (hv : v ∈ W) :
    ∃ u ∈ W.map g, (g^n) (v-u) = 0 := by
  induction n generalizing W v with
  | zero =>
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn),Submodule.mem_bot] at hv
    exact ⟨0,Submodule.zero_mem _,by rw [hv, sub_zero,map_zero]⟩
  | succ n ih =>
    have hl : W.map g ≤ W := by rintro _ ⟨y,hy,rfl⟩; exact hs y hy
    rcases hl.eq_or_lt with he|hlt
    · exact ⟨v,by rwa [he],by rw [sub_self,map_zero]⟩
    have hs' (x : V) (hx : x ∈ W.map g) : g x ∈ W.map g := ⟨x,hl hx,rfl⟩
    have hd := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := ih (W.map g) hs' (by omega) (g v) ⟨v,hv,rfl⟩
    exact ⟨u,hu,by rw [pow_succ,mul_apply_eq_comp,map_sub,he]⟩

variable [CharP K 2]

theorem shift_power (f : Module.End K V) (a : K) (n : ℕ) :
    (f-a • 1)^(2^n : ℕ) = f^(2^n : ℕ) - (a^(2^n : ℕ)) • 1 := by
  induction n with
  | zero => rw [pow_zero,pow_one,pow_one,pow_one]
  | succ n ih =>
    rw [pow_succ,pow_mul,ih,pow_mul,pow_mul]
    generalize f ^ (2^n : ℕ) = g
    generalize a ^ (2^n : ℕ) = b
    ext x
    simp only [pow_two, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self,map_sub,map_smul,smul_sub,smul_smul]
    have he : b • g x + b • g x = 0 := Vertex.twice (K := K) _
    have hz : (b*b) • x + (b*b) • x = 0 := Vertex.twice (K := K) _
    calc
      _ = (g (g x) - (b*b) • x) + ((b*b) • x + (b*b) • x) - (b • g x + b • g x) := by abel
      _ = _ := by rw [he,hz,add_zero,sub_zero]

variable [IsAlgClosed K] [Module.Finite K V]

theorem power_eigen_span (f : Module.End K V) (k : ℕ) (hk : Module.finrank K V ≤ 2^k) :
    ⊤ ≤ Submodule.span K {v : V | ∃ c : K, (f^(2^k : ℕ)) v = c • v} := by
  let W : Submodule K V := ⊤
  suffices hh : ∀ (n : ℕ) (M : Submodule K V), Module.finrank K M ≤ n →
      (∀ x ∈ M, f x ∈ M) → M ≤
      Submodule.span K {v : V | ∃ c : K, (f^(2^k : ℕ)) v = c • v} from
    hh (Module.finrank K W) W le_rfl (fun _ _ => Submodule.mem_top)
  intro n
  induction n with
  | zero =>
    intro M hm _
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hm)]
    exact bot_le
  | succ n ih =>
    intro M hm hs
    by_cases hz : M = ⊥
    · exact hz ▸ bot_le
    let : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hz
    obtain ⟨v,a,hv,he⟩ := eigenvector (f.restrict hs : Module.End K M)
    let g : Module.End K V := f-a • 1
    have hg (x : V) (hx : x ∈ M) : g x ∈ M := M.sub_mem (hs x hx) (M.smul_mem _ hx)
    have hlt : M.map g < M := by
      apply lt_of_le_of_ne
      · rintro _ ⟨y,hy,rfl⟩
        exact hg y hy
      intro eq
      have sur : Function.Surjective (g.restrict hg : Module.End K M) := by
        intro x
        obtain ⟨y,hy,ey⟩ := Submodule.mem_map.mp (show x.val ∈ M.map g by rw [eq]; exact x.property)
        exact ⟨⟨y,hy⟩,Subtype.ext ey⟩
      apply hv
      apply LinearMap.injective_iff_surjective.mpr sur
      rw [map_zero]
      apply Subtype.ext
      exact sub_eq_zero.mpr (congrArg Subtype.val he)
    have hs' (x : V) (hx : x ∈ M.map g) : f x ∈ M.map g := by
      obtain ⟨y,hy,rfl⟩ := hx
      exact ⟨f y,hs y hy,by simp only [g,LinearMap.sub_apply,LinearMap.smul_apply,
        one_apply_eq_self,map_sub,map_smul]⟩
    have hd := Submodule.finrank_lt_finrank_of_lt hlt
    intro x hx
    obtain ⟨u,hu,hu'⟩ := on_image g M hg (2^k) ((Submodule.finrank_le M).trans hk) x hx
    have heq : (f^(2^k : ℕ)) (x-u) = (a^(2^k : ℕ)) • (x-u) := by
      rw [show g = f-a • 1 from rfl,shift_power,LinearMap.sub_apply,LinearMap.smul_apply,
        one_apply_eq_self] at hu'
      exact sub_eq_zero.mp hu'
    have hm' := ih (M.map g) (by omega) hs' hu
    rw [← sub_add_cancel x u]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_,heq⟩) hm'

end
end CharTwo.Symbol
