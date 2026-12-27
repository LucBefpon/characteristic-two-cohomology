import CharTwo.TorusTate
import CharTwo.TheoremA

/-! # The initial-form comparison for a torus, on every fixed representative -/
namespace CharTwo
noncomputable section
set_option autoImplicit false

namespace Bar
variable (K V : Type) [Field K] [NonUnitalRing V] [Module K V]
  [IsScalarTower K V V] [SMulCommClass K V V]

theorem nontrivial_cup : Nontrivial (H K V) := by
  refine nontrivial_of_ne 1 0 fun he => ?_
  obtain ⟨f,hf⟩ := cls_eq_zero_iff (z := 1) |>.mp ((map_one (cls K V)).trans he)
  have ht := congrArg (fun u : Cochain K V => u []) hf
  change Raw.d f.val [] = (1 : K) at ht
  exact zero_ne_one ((Raw.d_nil _).symm.trans ht)

end Bar

namespace AffineGroup
open Symbol
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  (G : AffineGroup K A) [Algebra.FiniteType K A]

theorem initialClass_zero (s : G.Smooth) (z : Frontier.Tate.fixedRing G.σ.toRingHom)
    (hz : z.val ∈ G.m ^ 0) :
    G.initialClass s z hz = algebraMap K G.H (G.ε z.val) := by
  have h : G.initial s z.val hz = algebraMap K G.Q (G.ε z.val) := by
    unfold AffineGroup.initial
    rw [← (G.adicIso s).commutes, gr_algebraMap]
    apply congrArg (G.adicIso s)
    apply (term_eq_iff _ _ _).mpr
    change z.val - _ ∈ G.m ^ (0+1)
    rw [pow_one, mem_m, map_sub, AlgHom.commutes]
    exact sub_self _
  apply G.comparison.injective
  rw [G.initialClass_poly, AlgEquiv.commutes, ← G.polyD.cls.commutes]
  exact congrArg G.polyD.cls (Subtype.ext h)

namespace Torus
variable {G} {r : ℕ} (T : G.Torus r) (full : Function.Surjective T.τ)
  (sep : G.separating)
include full sep

theorem cup_zero : G.Hq 0 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨c,rfl⟩ := T.cup_scalar full sep x
  rw [Algebra.algebraMap_eq_smul_one]
  exact (G.Hq 0).smul_mem _ Bar.one_mem_degree

theorem cup_positive {n : ℕ} (hn : n ≠ 0) : G.Hq n = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  have h0 : x ∈ G.Hq 0 := by rw [T.cup_zero full sep]; trivial
  exact (Bar.component_same hx).symm.trans (Bar.component_other h0 hn)

variable [Infinite K]

omit [Algebra.FiniteType K A] in
theorem gr_scalar : Function.Surjective (algebraMap K G.GrT) := by
  intro x
  induction x using gr_induction G.F with
  | zero => exact ⟨0,map_zero _⟩
  | add a b ha hb =>
    obtain ⟨s,rfl⟩ := ha
    obtain ⟨t,rfl⟩ := hb
    exact ⟨_,map_add _ s t⟩
  | hom n a ha =>
    by_cases hn : n = 0
    · subst n
      obtain ⟨s,hs⟩ := T.tate_scalar full sep a
      exact ⟨s,term_congr _ hs⟩
    · have h : a = 0 := by rwa [T.positive_filtration full sep hn, Ideal.mem_bot] at ha
      subst a
      exact ⟨0,by rw [map_zero,term_zero]⟩

omit [Algebra.FiniteType K A] full sep [Infinite K] in
theorem gr_nontrivial (G : AffineGroup K A) : Nontrivial G.GrT := by
  refine nontrivial_of_ne 1 0 fun h => ?_
  have hm := (term_eq_zero_iff G.F (mem_zero G.F 1)).mp ((term_one G.F _).trans h)
  exact G.F_one_proper ((Ideal.eq_top_iff_one _).mpr hm)

def symbolIso (s : G.Smooth) : G.SymbolIso s := by
  let := Bar.nontrivial_cup K G.Aug
  let := gr_nontrivial G
  let e : K ≃ₐ[K] G.GrT := AlgEquiv.ofBijective (Algebra.ofId _ _)
    ⟨(algebraMap K G.GrT).injective,T.gr_scalar full sep⟩
  let f : K ≃ₐ[K] G.H := AlgEquiv.ofBijective (Algebra.ofId _ _)
    ⟨(algebraMap K G.H).injective,T.cup_scalar full sep⟩
  refine ⟨e.symm.trans f, fun n z hz => ?_⟩
  by_cases hn : n = 0
  · subst n
    rw [G.initialClass_zero, ← (e.symm.trans f).commutes, gr_algebraMap]
    exact congrArg (e.symm.trans f) (term_congr _ (T.tate_class full sep z))
  · have ht : cls G.σ.toRingHom z ∈ G.F n := cls_mem_F hz
    rw [T.positive_filtration full sep hn, Ideal.mem_bot] at ht
    have hh := G.initialClass_mem s z hz
    rw [T.cup_positive full sep hn, Submodule.mem_bot] at hh
    have hterm : term G.F n (cls G.σ.toRingHom z) (cls_mem_F hz) = 0 :=
      (term_eq_zero_iff _ _).mpr (by rw [ht]; exact Ideal.zero_mem _)
    rw [hterm, map_zero, hh]

end Torus
end AffineGroup
end
end CharTwo
