import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Weight spaces and projection to a single character

The group and the sets of torus and unipotent points are parameters. The
character labels have integer heights. A split action is supplied only with
finite decompositions into eigenvectors. Projection to any given weight is
then constructed by interpolation on the torus, in a way that commutes
with every intertwiner and preserves every torus-stable subspace.
-/

namespace CharTwo.Symbol
noncomputable section
set_option autoImplicit false

/-- The ordinary action on points of a linear representation. -/
abbrev Action (K H V : Type) [Field K] [Group H] [AddCommGroup V] [Module K V] :=
  H →* Module.End K V

/-- Character data needed in the two height arguments. -/
structure Weights (K H Λ : Type) [Field K] [Group H] where
  torus : Set H
  upper : Set H
  lower : Set H
  χ : Λ → H → K
  ht : Λ → ℤ
  separate : ∀ {i j}, i ≠ j → ∃ t ∈ torus, χ i t ≠ χ j t

namespace Weights

variable {K H Λ V M : Type} [Field K] [Group H] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M]
  (W : Weights K H Λ) (ρ : Action K H V)

def eig (i : Λ) : Submodule K V where
  carrier := {x | ∀ t ∈ W.torus, ρ t x = W.χ i t • x}
  zero_mem' _ _ := by rw [map_zero, smul_zero]
  add_mem' hx hy t ht := by rw [map_add, hx t ht, hy t ht, smul_add]
  smul_mem' c x hx t ht := by rw [map_smul, hx t ht, smul_comm]

theorem mem_eig {i : Λ} {x : V} :
    x ∈ W.eig ρ i ↔ ∀ t ∈ W.torus, ρ t x = W.χ i t • x := Iff.rfl

def Highest (i : Λ) (x : V) : Prop :=
  x ∈ W.eig ρ i ∧ ∀ u ∈ W.upper, ρ u x = x

def Stable (S : Submodule K V) : Prop := ∀ g : H, ∀ x ∈ S, ρ g x ∈ S

/-- Splitting is a pointwise finite sum condition, without any chosen
projection maps. -/
def Split : Prop :=
  ∀ x : V, ∃ (s : Finset Λ) (v : Λ → V), (∀ i, v i ∈ W.eig ρ i) ∧
    (∀ i ∉ s, v i = 0) ∧ ∑ i ∈ s, v i = x

variable {W ρ} {π : Action K H M}

open Classical in
/-- One elementary interpolation operator keeps weight i and removes j. -/
def step (W : Weights K H Λ) (ρ : Action K H V) (i j : Λ) : Module.End K V :=
  if h : i = j then 1 else
    let t := Classical.choose (W.separate h)
    (W.χ i t - W.χ j t)⁻¹ • (ρ t - W.χ j t • (1 : Module.End K V))

theorem step_same {i : Λ} {x : V} (hx : x ∈ W.eig ρ i) (j : Λ) :
    W.step ρ i j x = x := by
  classical
  by_cases h : i = j
  · rw [step, dite_eq_left h, one_apply_eq_self]
  let t := Classical.choose (W.separate h)
  obtain ⟨ht, hc⟩ := Classical.choose_spec (W.separate h)
  rw [step, dite_eq_right h]
  change ((W.χ i t - W.χ j t)⁻¹ • (ρ t - W.χ j t • (1 : Module.End K V))) x = _
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    (mem_eig _ _).mp hx t ht, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hc)]

theorem step_kill {i j : Λ} {x : V} (hx : x ∈ W.eig ρ j) (hne : i ≠ j) :
    W.step ρ i j x = 0 := by
  classical
  let t := Classical.choose (W.separate hne)
  rw [step, dite_eq_right hne]
  change ((W.χ i t - W.χ j t)⁻¹ • (ρ t - W.χ j t • (1 : Module.End K V))) x = _
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    (mem_eig _ _).mp hx t (Classical.choose_spec (W.separate hne)).1, sub_self, smul_zero]

theorem step_mem {S : Submodule K V} (hS : ∀ t ∈ W.torus, ∀ y ∈ S, ρ t y ∈ S)
    {x : V} (hx : x ∈ S) (i j : Λ) : W.step ρ i j x ∈ S := by
  classical
  by_cases h : i = j
  · rw [step, dite_eq_left h, one_apply_eq_self]
    exact hx
  let t := Classical.choose (W.separate h)
  rw [step, dite_eq_right h]
  change ((W.χ i t - W.χ j t)⁻¹ • (ρ t - W.χ j t • (1 : Module.End K V))) x ∈ S
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  exact S.smul_mem _ (S.sub_mem (hS _ (Classical.choose_spec (W.separate h)).1 x hx)
    (S.smul_mem _ hx))

theorem step_intertwine (f : V →ₗ[K] M)
    (hf : ∀ t ∈ W.torus, ∀ x, f (ρ t x) = π t (f x))
    (i j : Λ) (x : V) : f (W.step ρ i j x) = W.step π i j (f x) := by
  classical
  by_cases h : i = j
  · rw [step, step, dite_eq_left h, dite_eq_left h]; rfl
  let t := Classical.choose (W.separate h)
  rw [step, step, dite_eq_right h, dite_eq_right h]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self, map_smul, map_sub]
  rw [hf t (Classical.choose_spec (W.separate h)).1]

/-- Projection by applying one elementary operator per weight in a list. -/
def extract (W : Weights K H Λ) (ρ : Action K H V) (i : Λ) : List Λ → Module.End K V
  | [] => 1
  | j :: s => W.step ρ i j * W.extract ρ i s

theorem extract_same {i : Λ} {x : V} (hx : x ∈ W.eig ρ i) (s : List Λ) :
    W.extract ρ i s x = x := by
  induction s with
  | nil => rfl
  | cons j s ih => rw [extract, mul_apply_eq_comp, ih, step_same hx]

theorem extract_mem {S : Submodule K V} (hS : ∀ t ∈ W.torus, ∀ y ∈ S, ρ t y ∈ S)
    {x : V} (hx : x ∈ S) (i : Λ) (s : List Λ) : W.extract ρ i s x ∈ S := by
  induction s with
  | nil => exact hx
  | cons j s ih =>
    rw [extract, mul_apply_eq_comp]
    exact step_mem hS ih _ _

theorem extract_other {i j : Λ} (hne : i ≠ j) {x : V} (hx : x ∈ W.eig ρ j)
    (s : List Λ) (hs : j ∈ s) : W.extract ρ i s x = 0 := by
  induction s with
  | nil => simp at hs
  | cons k s ih =>
    rw [extract, mul_apply_eq_comp]
    by_cases hj : j ∈ s
    · rw [ih hj, map_zero]
    have he := (List.mem_cons.mp hs).resolve_right hj
    subst k
    apply step_kill _ hne
    apply extract_mem _ hx
    intro t ht v hv
    rw [(mem_eig _ _).mp hv t ht]
    exact (W.eig ρ j).smul_mem _ hv

theorem extract_intertwine (f : V →ₗ[K] M)
    (hf : ∀ t ∈ W.torus, ∀ x, f (ρ t x) = π t (f x))
    (i : Λ) (s : List Λ) (x : V) : f (W.extract ρ i s x) = W.extract π i s (f x) := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    rw [extract, extract, mul_apply_eq_comp, mul_apply_eq_comp, step_intertwine f hf, ih]

namespace Split

variable (d : W.Split ρ)

def support (d : W.Split ρ) (x : V) : Finset Λ := Classical.choose (d x)

def components (d : W.Split ρ) (x : V) : Λ → V :=
  Classical.choose (Classical.choose_spec (d x))

theorem weight (x : V) (i : Λ) : d.components x i ∈ W.eig ρ i :=
  (Classical.choose_spec (Classical.choose_spec (d x))).1 i

theorem zero_outside {x : V} {i : Λ} (hi : i ∉ d.support x) :
    d.components x i = 0 := (Classical.choose_spec (Classical.choose_spec (d x))).2.1 i hi

theorem total (x : V) : ∑ i ∈ d.support x, d.components x i = x :=
  (Classical.choose_spec (Classical.choose_spec (d x))).2.2

theorem extract_eq {x : V} (i : Λ) {s : List Λ} (hs : ∀ j ∈ d.support x, j ∈ s) :
    W.extract ρ i s x = d.components x i := by
  conv_lhs => rw [← d.total x, map_sum]
  rw [Finset.sum_eq_single i]
  · exact extract_same (d.weight x i) _
  · exact fun j hj hne => extract_other hne.symm (d.weight x j) _ (hs j hj)
  · exact fun hi => by rw [d.zero_outside hi, map_zero]

def proj (d : W.Split ρ) (i : Λ) : V →ₗ[K] V where
  toFun x := d.components x i
  map_add' x y := by
    let s := (d.support x).toList ++ (d.support y).toList ++ (d.support (x+y)).toList
    rw [← d.extract_eq i (x := x+y) (s := s) (fun j hj => by simp [s,hj]),
      ← d.extract_eq i (x := x) (s := s) (fun j hj => by simp [s,hj]),
      ← d.extract_eq i (x := y) (s := s) (fun j hj => by simp [s,hj]), map_add]
  map_smul' a x := by
    let s := (d.support x).toList ++ (d.support (a • x)).toList
    rw [← d.extract_eq i (x := a • x) (s := s) (fun j hj => by simp [s,hj]),
      ← d.extract_eq i (x := x) (s := s) (fun j hj => by simp [s,hj]), map_smul]
    rfl

theorem sum_proj (x : V) : ∑ i ∈ d.support x, d.proj i x = x := d.total x

theorem weight_proj (i : Λ) (x : V) : d.proj i x ∈ W.eig ρ i := d.weight x i

theorem proj_same {i : Λ} {x : V} (hx : x ∈ W.eig ρ i) : d.proj i x = x := by
  exact (d.extract_eq i (s := (d.support x).toList)
    (fun j hj => Finset.mem_toList.mpr hj)).symm.trans (extract_same hx _)

theorem proj_other {i j : Λ} {x : V} (hne : i ≠ j) (hx : x ∈ W.eig ρ j) :
    d.proj i x = 0 := by
  exact (d.extract_eq i (s := j :: (d.support x).toList)
    (fun _ hm => List.mem_cons_of_mem _ (Finset.mem_toList.mpr hm))).symm.trans
    (extract_other hne hx _ (List.mem_cons_self ..))

theorem proj_mem {S : Submodule K V} (hS : ∀ t ∈ W.torus, ∀ y ∈ S, ρ t y ∈ S)
    {x : V} (hx : x ∈ S) (i : Λ) : d.proj i x ∈ S := by
  change d.components x i ∈ S
  rw [← d.extract_eq i (s := (d.support x).toList) (fun _ hm => Finset.mem_toList.mpr hm)]
  exact extract_mem hS hx _ _

theorem natural (d' : W.Split π) (f : V →ₗ[K] M)
    (hf : ∀ t ∈ W.torus, ∀ x, f (ρ t x) = π t (f x)) (i : Λ) (x : V) :
    f (d.proj i x) = d'.proj i (f x) := by
  let s := (d.support x).toList ++ (d'.support (f x)).toList
  change f (d.components x i) = d'.components (f x) i
  rw [← d.extract_eq i (s := s) (fun j hj => by simp [s,hj]),
    ← d'.extract_eq i (s := s) (fun j hj => by simp [s,hj])]
  exact extract_intertwine f hf i _ x

theorem torus_proj {t : H} (ht : t ∈ W.torus) (i : Λ) (x : V) :
    d.proj i (ρ t x) = W.χ i t • d.proj i x := by
  rw [← d.sum_proj x, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(mem_eig _ _).mp (d.weight_proj j x) t ht, map_smul]
  by_cases hij : i = j
  · rw [hij]
  · rw [d.proj_other hij (d.weight_proj _ _), smul_zero, smul_zero]

theorem zero_of_proj {x : V} (h : ∀ i, d.proj i x = 0) : x = 0 := by
  rw [← d.sum_proj x]
  exact Finset.sum_eq_zero fun i _ => h i

theorem exists_proj {x : V} (h : x ≠ 0) : ∃ i, d.proj i x ≠ 0 := by
  by_contra! hx
  exact h (d.zero_of_proj hx)

end Split
end Weights
end
end CharTwo.Symbol
