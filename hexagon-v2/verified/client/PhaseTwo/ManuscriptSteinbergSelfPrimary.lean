import CharTwo.VertexTorusStructure
import PhaseTwo.ManuscriptPicardPower

/-! # Powers in a maximal torus in positive characteristic -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Centralizer

open Module.End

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

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem shift_power (f : Module.End K V) (a : K) (n : ℕ) :
    (f-a • 1)^(p^n : ℕ) = f^(p^n : ℕ) - (a^(p^n : ℕ)) • 1 := by
  nontriviality V
  let := charP_of_injective_algebraMap (algebraMap K (Module.End K V)).injective p
  rw [sub_pow_char_pow_of_commute p n ((Commute.one_right f).smul_right a),
    smul_pow,one_pow]

variable [IsAlgClosed K] [Module.Finite K V]

theorem power_eigen_span (f : Module.End K V) (k : ℕ) (hk : Module.finrank K V ≤ p^k) :
    ⊤ ≤ Submodule.span K {v : V | ∃ c : K, (f^(p^k : ℕ)) v = c • v} := by
  let W : Submodule K V := ⊤
  suffices hh : ∀ (n : ℕ) (M : Submodule K V), Module.finrank K M ≤ n →
      (∀ x ∈ M, f x ∈ M) → M ≤
      Submodule.span K {v : V | ∃ c : K, (f^(p^k : ℕ)) v = c • v} from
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
    obtain ⟨u,hu,hu'⟩ := on_image g M hg (p^k) ((Submodule.finrank_le M).trans hk) x hx
    have heq : (f^(p^k : ℕ)) (x-u) = (a^(p^k : ℕ)) • (x-u) := by
      rw [show g = f-a • 1 from rfl,shift_power,LinearMap.sub_apply,LinearMap.smul_apply,
        one_apply_eq_self] at hu'
      exact sub_eq_zero.mp hu'
    have hm' := ih (M.map g) (by omega) hs' hu
    rw [← sub_add_cancel x u]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_,heq⟩) hm'

open AffineGroup.Torus

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} {r : ℕ}
    [Algebra.FiniteType K A]

theorem power (p : ℕ) [Fact p.Prime] [CharP K p] (T : G.Torus r)
    (h : T.Maximal) (sep : G.separating) :
    ∃ m : ℕ, 0 < m ∧ ∀ c ∈ Subgroup.centralizer (T.τ.range : Set (G.Point K)),
      c^m ∈ T.τ.range := by
  obtain ⟨W,π,n,b,⟨M⟩⟩ := MatrixModel.exists_model G sep
  let : Module.Finite K W := Module.Finite.of_basis b
  let k := Module.finrank K W
  have hk : k ≤ p^k := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le k)
  obtain ⟨m,hm,hp⟩ := M.diagonal_power (T.maximal_iff.mp h)
    (fun _ hx => (hx (Subgroup.mem_top _)).elim)
  refine ⟨p^k*m,Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) hm,fun c ht => ?_⟩
  have hs : ⊤ ≤ Submodule.span K {v : W | ∃ a : K, π (c^(p^k : ℕ)) v = a • v} := by
    rw [map_pow]
    exact power_eigen_span (π c) k hk
  obtain ⟨b',w,hw,he⟩ := T.simultaneous_basis M.reg _ (Subgroup.pow_mem _ ht _) hs b
  obtain ⟨z,hz⟩ := diagonal_of_eigen b' he
  have ht' : ∀ g ∈ T.τ.range, ∃ z, π g = diagonal b' z := by
    rintro _ ⟨t,rfl⟩
    exact diagonal_of_eigen b' fun i => ⟨_,hw i t⟩
  obtain ⟨e⟩ := inBasis_of ht'
  obtain ⟨g,hg,he'⟩ := hp b' e z ⟨_,Subgroup.mem_top _,hz⟩
  have hh : c^(p^k*m : ℕ) = g := M.injective (by rw [he',pow_mul,map_pow,hz,map_pow])
  rwa [hh]

end Centralizer

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
