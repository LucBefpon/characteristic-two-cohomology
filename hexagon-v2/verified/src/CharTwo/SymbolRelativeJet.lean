import CharTwo.SymbolCascadeDensity

/-!
# Initial forms on a reduced subgroup

Every first-order functional which kills the tangent space of a
subgroup comes from a function vanishing on that subgroup. After
subtracting such functions, initial forms can be chosen to depend
only on a projection onto the tangent space.
-/
namespace CharTwo.AffineGroup
open Symbol Symbol.RationalPath MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

def vanishIdeal (S : Set (G.Point K)) : Ideal A where
  carrier := {a | ∀ g ∈ S, g.eval a = 0}
  zero_mem' _ _ := map_zero _
  add_mem' ha hb g hg := by rw [map_add,ha g hg,hb g hg,zero_add]
  smul_mem' a b hb g hg := by rw [smul_eq_mul,map_mul,hb g hg,mul_zero]

variable (B : Subgroup (G.Point K))

theorem vanishIdeal_le : vanishIdeal (B : Set (G.Point K)) ≤ G.m := by
  intro x hx
  apply (G.mem_m x).mpr
  have h := hx 1 B.one_mem
  rwa [Point.one_eval,Algebra.algebraMap_self_apply] at h

def tangentProjection : G.lie →ₗ[K] G.lie :=
  (subgroupLie B).projection _ (Classical.choose_spec (subgroupLie B).exists_isCompl)

theorem tangentProjection_mem (x : G.lie) : tangentProjection B x ∈ subgroupLie B :=
  ((subgroupLie B).projectionOnto _ (Classical.choose_spec
    (subgroupLie B).exists_isCompl) x).property

theorem tangentProjection_eq {x : G.lie} (hx : x ∈ subgroupLie B) :
    tangentProjection B x = x :=
  Submodule.projection_apply_of_mem_left _ hx

variable [CharP K 2] [Algebra.FiniteType K A]

theorem cotangent_of_vanish (φ : Module.Dual K G.lie)
    (hφ : ∀ v ∈ subgroupLie B, φ v = 0) :
    ∃ x ∈ vanishIdeal (B : Set (G.Point K)), G.jetCovector x = φ := by
  let := G.finite_lie
  let D := (Submodule.restrictScalars K (vanishIdeal (B : Set (G.Point K)))).map G.jetCovector
  suffices φ ∈ D by exact Submodule.mem_map.mp this
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D)]
  apply (Submodule.mem_dualAnnihilator φ).mpr
  intro v hv
  apply hφ
  intro a ha
  exact (Submodule.mem_dualCoannihilator v).mp hv (G.jetCovector a)
    (Submodule.mem_map.mpr ⟨a,ha,rfl⟩)

theorem adjust_linear {x : A} (hx : x ∈ G.m) :
    ∃ y ∈ G.m, (∀ g ∈ B, g.eval y = g.eval x) ∧
      ∀ v : G.lie, G.jetCovector y (tangentProjection B v) = G.jetCovector y v := by
  obtain ⟨z,hz,he⟩ := cotangent_of_vanish B
    (G.jetCovector x - (G.jetCovector x).comp (tangentProjection B)) (by
      intro v hv
      rw [LinearMap.sub_apply,LinearMap.comp_apply,tangentProjection_eq B hv,sub_self])
  refine ⟨x-z,G.m.sub_mem hx (vanishIdeal_le B hz),fun g hg => ?_,fun v => ?_⟩
  · rw [map_sub,hz g hg,sub_zero]
  · rw [map_sub,he,sub_sub_cancel,LinearMap.comp_apply,LinearMap.comp_apply,
      tangentProjection_eq B (tangentProjection_mem B _)]

def RelativeSymbol (z : A) (n : ℕ) : Prop :=
  ∃ y : A, ∃ hy : y ∈ G.m ^ n, (∀ g ∈ B, g.eval y = g.eval z) ∧
    ∃ p : G.Q, G.fromPolynomial p = term (adic G.m) n y hy ∧
      (∀ v : G.lie, G.model.atVector (tangentProjection B v) p = G.model.atVector v p) ∧
      ∀ (f : K → G.Point K) (v : G.lie), HasVelocity f v →
        Leading n (fun t => (f t).eval y) (G.model.atVector v p)

theorem relative_symbol {n : ℕ} {z : A} (hz : z ∈ G.m ^ n) : RelativeSymbol B z n := by
  induction n generalizing z with
  | zero =>
    refine ⟨z,hz,fun _ _ => rfl,C (G.ε z),?_,fun v => ?_,fun f v h => ?_⟩
    · rw [C_eq_algebraMap,AlgHom.commutes]
      exact (G.residue_term z).symm
    · rw [Restricted.atVector_C,Restricted.atVector_C]
    · rw [Restricted.atVector_C]
      exact (h z).leading
  | succ n ih =>
    rw [pow_succ] at hz
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      obtain ⟨x',hx',he,p,hp,hv,h⟩ := ih hx
      obtain ⟨y',hy',he',hv'⟩ := adjust_linear B hy
      have hy₁ : y' ∈ G.m ^ 1 := by simpa only [pow_one]
      refine ⟨x'*y',by rw [pow_succ]; exact Ideal.mul_mem_mul hx' hy',fun g hg => ?_,
        p * G.linearJet y',?_,fun v => ?_,fun f v hf => ?_⟩
      · rw [map_mul,map_mul,he g hg,he' g hg]
      · rw [map_mul,hp,G.fromPolynomial_linear,G.linearSymbol_mem hy₁,term_mul]
      · simp only [map_mul,hv,G.linearJet_apply,Restricted.atVector_linear,hv']
      · simp only [map_mul,G.linearJet_apply,Restricted.atVector_linear,G.jetCovector_apply]
        have hk := hf y'
        simp only [RationalPath.First,(G.mem_m _).mp hy',sub_zero] at hk
        exact (h f v hf).mul hk
    | add x hx y hy ix iy =>
      obtain ⟨x',hx',he,p,hp,hv,h⟩ := ix
      obtain ⟨y',hy',he',q,hq,hw,k⟩ := iy
      refine ⟨x'+y',Ideal.add_mem _ hx' hy',fun g hg => ?_,p+q,?_,fun v => ?_,fun f v hf => ?_⟩
      · rw [map_add,map_add,he g hg,he' g hg]
      · rw [map_add,hp,hq,term_add]
      · rw [map_add,map_add,hv,hw]
      · simp only [map_add]
        exact (h f v hf).add (k f v hf)

end
end CharTwo.AffineGroup
