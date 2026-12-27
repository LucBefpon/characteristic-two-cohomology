import CharTwo.SymbolHeight
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Matrix coefficients of simple modules with distinct highest weights

The simultaneous coefficient map is injective. In a relation, translate
a nonzero column of maximal highest weight and project to that weight.
All other modules disappear. The remaining columns belong to one line,
whose translates span its whole simple module. This gives independence
over the original field, without extending scalars.
-/
namespace CharTwo.Symbol
noncomputable section
set_option autoImplicit false

variable {K Γ Λ I : Type} [Field K] [Group Γ] {W : Weights K Γ Λ}
  {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

def productAction (π : ∀ i, Action K Γ (V i)) : Action K Γ (∀ i, V i) where
  toFun g := LinearMap.pi fun i => (π i g).comp (LinearMap.proj i)
  map_one' := by
    ext x i
    change π i 1 (x i) = x i
    rw [map_one,one_apply_eq_self]
  map_mul' g h := by
    ext x i
    change π i (g*h) (x i) = π i g (π i h (x i))
    rw [map_mul,mul_apply_eq_comp]

theorem product_split [Fintype I] (π : ∀ i, Action K Γ (V i)) (s : ∀ i, W.Split (π i)) :
    W.Split (productAction π) := by
  classical
  intro x
  let S := Finset.univ.biUnion (fun i => (s i).support (x i))
  refine ⟨S,fun j i => (s i).proj j (x i),?_,?_,?_⟩
  · intro j t ht
    funext i
    exact (W.mem_eig _).mp ((s i).weight_proj j (x i)) t ht
  · intro j hj
    funext i
    exact (s i).zero_outside fun h => hj (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
  · funext i
    rw [Finset.sum_apply]
    have hs : (s i).support (x i) ⊆ S :=
      fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
    rw [← Finset.sum_subset (f := fun j => (s i).proj j (x i)) hs (fun j _ hj => (s i).zero_outside hj)]
    exact (s i).sum_proj (x i)

/-- The ordinary irreducibility and highest-weight data used below. -/
structure SimpleFamily (W : Weights K Γ Λ) (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] where
  label : I → Λ
  distinct : Function.Injective label
  act : ∀ i, Action K Γ (V i)
  split : ∀ i, W.Split (act i)
  simple : ∀ i (x : V i), x ≠ 0 →
    Submodule.span K (Set.range (fun g => act i g x)) = ⊤
  top : ∀ i, V i
  nonzero : ∀ i, top i ≠ 0
  weight : ∀ i, top i ∈ W.eig (act i) (label i)
  peak : ∀ i a (x : V i), x ∈ W.eig (act i) a → x ≠ 0 →
    W.ht a < W.ht (label i) ∨ (a = label i ∧ ∃ c : K, x = c • top i)

namespace SimpleFamily
variable (F : SimpleFamily W V)

theorem orbit_test {M : Type} [AddCommGroup M] [Module K M] (i : I) (x : V i) (hn : x ≠ 0)
    (f : V i →ₗ[K] M) (h : ∀ g, f (F.act i g x) = 0) (y : V i) : f y = 0 := by
  have hs : Submodule.span K (Set.range fun g => F.act i g x) ≤ f.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact h g)
  rw [F.simple i x hn] at hs
  exact hs Submodule.mem_top

theorem translate_top (i : I) (x : V i) (hn : x ≠ 0) :
    ∃ g, (F.split i).proj (F.label i) (F.act i g x) ≠ 0 := by
  by_contra! hz
  exact F.nonzero i (((F.split i).proj_same (F.weight i)).symm.trans
    (F.orbit_test i x hn _ hz (F.top i)))

abbrev Col (K : Type) [Field K] (V : I → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] (i : I) := Fin (Module.finrank K (V i))

abbrev Source (K : Type) [Field K] (V : I → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] := ∀ i, Col K V i → V i

def action : Action K Γ (Source K V) :=
  productAction fun i => productAction (fun _ : Col K V i => F.act i)

theorem action_apply (g : Γ) (x : Source K V) (i : I) (j : Col K V i) :
    F.action g x i j = F.act i g (x i j) := rfl

variable [Fintype I]

theorem decomposition : W.Split F.action :=
  product_split _ fun i => product_split _ fun _ => F.split i

theorem decomposition_apply (a : Λ) (x : Source K V) (i : I) (j : Col K V i) :
    F.decomposition.proj a x i j = (F.split i).proj a (x i j) :=
  F.decomposition.natural (F.split i) (show Source K V →ₗ[K] V i from
    { toFun := fun x => x i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
    (fun _ _ _ => rfl) a x

variable [∀ i, Module.Finite K (V i)]

abbrev coord (i : I) (j : Col K V i) := (Module.finBasis K (V i)).coord j

def test (x : Source K V) (g : Γ) : K :=
  ∑ i, ∑ j, coord i j (F.act i g (x i j))

def relations : Submodule K (Source K V) where
  carrier := {x | ∀ g, F.test x g = 0}
  zero_mem' g := by simp [test]
  add_mem' := by
    intro x y hx hy g
    have he : F.test (x+y) g = F.test x g + F.test y g := by
      simp only [test,Pi.add_apply,map_add,Finset.sum_add_distrib]
    rw [he,hx g,hy g,add_zero]
  smul_mem' := by
    intro c x hx g
    have he : F.test (c • x) g = c • F.test x g := by
      simp only [test,Pi.smul_apply,map_smul,Finset.smul_sum]
    rw [he,hx g,smul_zero]

theorem stable : Weights.Stable F.action F.relations := by
  intro g x hx h
  have he : F.test (F.action g x) h = F.test x (h*g) := by
    simp only [test,action_apply,map_mul,mul_apply_eq_comp]
  exact he.trans (hx _)

end SimpleFamily
end
end CharTwo.Symbol
