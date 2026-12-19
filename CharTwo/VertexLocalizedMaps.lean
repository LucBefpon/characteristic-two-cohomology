import CharTwo.VertexBaer
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.LinearAlgebra.StdBasis

/-!
# Clearing denominators of maps into localized modules

The source is finite over a noetherian ring. One denominator suffices
for the images of all its generators and another makes the relations
hold before localization. The target module can be arbitrary.
-/

noncomputable section
namespace CharTwo.Vertex.Injective
set_option autoImplicit false

variable {R M N E : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup E] [Module R E]

theorem common_multiple (S : Submonoid R) (P : Submodule R N) (hP : P.FG) (f : N →ₗ[R] E)
    (Y : Submodule R E) (h : ∀ x ∈ P, ∃ s : S, s.val • f x ∈ Y) :
    ∃ s : S, ∀ x ∈ P, s.val • f x ∈ Y := by
  induction P,hP using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨s,hs⟩ := h x (Submodule.subset_span (Set.mem_singleton _))
    refine ⟨s,fun z hz => ?_⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul,smul_comm]
    exact Y.smul_mem c hs
  | sup A B _ _ ihA ihB =>
    obtain ⟨s,hs⟩ := ihA fun x hx => h x (Submodule.mem_sup_left hx)
    obtain ⟨t,ht⟩ := ihB fun x hx => h x (Submodule.mem_sup_right hx)
    refine ⟨s*t,fun z hz => ?_⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add,smul_add,Submonoid.coe_mul,mul_smul,mul_smul,smul_comm s.val t.val (f x)]
    exact Y.add_mem (Y.smul_mem _ (hs x hx)) (Y.smul_mem _ (ht y hy))

variable (S : Submonoid R) (l : M →ₗ[R] E) [IsLocalizedModule S l]

theorem common_image [Module.Finite R N] (f : N →ₗ[R] E) :
    ∃ s : S, ∀ x, s.val • f x ∈ l.range := by
  have h (x : N) (_ : x ∈ (⊤ : Submodule R N)) : ∃ s : S, s.val • f x ∈ l.range := by
    obtain ⟨⟨y,t⟩,he⟩ := IsLocalizedModule.surj S l (f x)
    exact ⟨t,y,he.symm⟩
  obtain ⟨s,hs⟩ := common_multiple S _ Module.Finite.fg_top f l.range h
  exact ⟨s,fun x => hs x Submodule.mem_top⟩

omit [IsLocalizedModule S l] in
theorem free_lift {n : ℕ} (f : (Fin n → R) →ₗ[R] E) (s : S)
    (h : ∀ x, s.val • f x ∈ l.range) :
    ∃ g : (Fin n → R) →ₗ[R] M, ∀ y, l (g y) = s.val • f y := by
  let b := Pi.basisFun R (Fin n)
  choose m hm using fun i => show ∃ y, l y = s.val • f (b i) from h (b i)
  let g := b.constr R m
  have e : l.comp g = s.val • f := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.smul_apply,show g (b i) = m i from b.constr_basis R m i]
    exact hm i
  exact ⟨g,fun y => LinearMap.congr_fun e y⟩

theorem lift_finite [IsNoetherianRing R] [Module.Finite R N] (f : N →ₗ[R] E) :
    ∃ (s : S) (g : N →ₗ[R] M), ∀ x, l (g x) = s.val • f x := by
  obtain ⟨n,q,hq⟩ := (Submodule.fg_iff_exists_fin_linearMap R N).mp
    (Module.Finite.fg_top (R := R) (M := N))
  have sur := LinearMap.range_eq_top.mp hq
  obtain ⟨s,hs⟩ := common_image S l (f.comp q)
  obtain ⟨g,hg⟩ := free_lift S l (f.comp q) s hs
  have ker (x) (hx : x ∈ q.ker) : ∃ t : S, t.val • g x ∈ (⊥ : Submodule R M) := by
    have he : l (g x) = 0 := by
      rw [hg,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero,smul_zero]
    obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_zero_iff S l).mp he
    exact ⟨t,ht⟩
  let := isNoetherian_of_isNoetherianRing_of_finite R (Fin n → R)
  obtain ⟨t,ht⟩ := common_multiple S _ (IsNoetherian.noetherian q.ker) g ⊥ ker
  have sh : Short q.ker.subtype q := ⟨Subtype.val_injective,Submodule.range_subtype _,sur⟩
  obtain ⟨a,ha⟩ := sh.factor (t.val • g) (fun y => ht _ y.property)
  refine ⟨t*s,a,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := sur x
  rw [ha,LinearMap.smul_apply,map_smul,hg,LinearMap.comp_apply,Submonoid.coe_mul,mul_smul]

end CharTwo.Vertex.Injective
