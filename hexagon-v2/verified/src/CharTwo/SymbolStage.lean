import CharTwo.SymbolHeight
import Frontier.TateExact

/-!
# Detection through two successive invariant subspaces

Work directly on representatives in the ambient representation. An
element in the kernel of evaluation and outside the norm space yields
a weight vector fixed by the upper subgroup modulo norms. Any lift of
its top row at the same height is unique modulo norms by torus projection.
-/
namespace CharTwo.Symbol
open Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K V R Γ Λ : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup R] [Module K R] [Group Γ]

structure Stage (s : V →ₗ[K] V) where
  space : Submodule K V
  invariant : ∀ x ∈ space, s x ∈ space

namespace Stage

variable {s : V →ₗ[K] V} (P Q : Stage s) (e : V →ₗ[K] R)

def act : P.space →ₗ[K] P.space := s.restrict fun x hx => P.invariant x hx

theorem act_val (x : P.space) : (P.act x).val = s x.val := rfl

theorem involutive (hs : Function.Involutive s) : Function.Involutive P.act :=
  fun x => Subtype.ext (hs x.val)

def norms : Submodule K V := P.space.map (LinearMap.id + s)

theorem mem_norms (x : V) : x ∈ P.norms ↔ ∃ y ∈ P.space, y + s y = x := Iff.rfl

theorem norms_le : P.norms ≤ P.space := by
  rintro _ ⟨y,hy,rfl⟩
  exact P.space.add_mem hy (P.invariant y hy)

theorem norms_mono (h : P.space ≤ Q.space) : P.norms ≤ Q.norms :=
  Submodule.map_mono h

theorem norms_fixed (hs : Function.Involutive s) {x : V} (hx : x ∈ P.norms) : s x = x := by
  obtain ⟨y,_,rfl⟩ := (P.mem_norms _).mp hx
  rw [map_add, hs y, add_comm]

theorem norms_zero (kill : ∀ x, e (x + s x) = 0) {x : V} (hx : x ∈ P.norms) : e x = 0 := by
  obtain ⟨y,_,rfl⟩ := (P.mem_norms _).mp hx
  exact kill y

def Detect : Prop := ∀ x ∈ P.space, s x = x → e x = 0 → x ∈ P.norms

/-- Kernel of all leading tests on representatives. -/
def lower : Submodule K V := P.space ⊔ Q.norms

theorem lower_detect (hs : Function.Involutive s) (kill : ∀ x, e (x+s x) = 0)
    (hle : P.space ≤ Q.space) (det : P.Detect e)
    {x : V} (hx : x ∈ P.lower Q) (hfix : s x = x) (hz : e x = 0) : x ∈ Q.norms := by
  obtain ⟨y,hy,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  have hby := Q.norms_fixed hs hb
  rw [map_add, hby, add_left_inj] at hfix
  rw [map_add, Q.norms_zero e kill hb, add_zero] at hz
  exact Q.norms.add_mem (P.norms_mono Q hle (det y hy hfix hz)) hb

variable {W : Weights K Γ Λ} {ρ : Action K Γ V} (d : W.Split ρ)

theorem norms_stable (h : Weights.Stable ρ P.space)
    (hs : ∀ g x, s (ρ g x) = ρ g (s x)) : Weights.Stable ρ P.norms := by
  intro g x hx
  obtain ⟨y,hy,rfl⟩ := (P.mem_norms _).mp hx
  exact (P.mem_norms _).mpr ⟨_,h g y hy,by rw [hs,map_add]⟩

/-- The preceding stage cannot alter this weight in a lift. -/
theorem top_unique {m : ℤ} (bound : ∀ x ∈ P.space, d.Bound (m-1) x)
    (hQ : Weights.Stable ρ Q.space) (hs : ∀ g x, s (ρ g x) = ρ g (s x))
    {i : Λ} (hi : W.ht i = m) {x : V} (hx : x ∈ W.eig ρ i) (hl : x ∈ P.lower Q) :
    x ∈ Q.norms := by
  obtain ⟨y,hy,b,hb,rfl⟩ := Submodule.mem_sup.mp hl
  have h := d.proj_same hx
  rw [map_add, bound y hy _ (by omega), zero_add] at h
  exact h ▸ d.proj_mem (fun t _ => Q.norms_stable hQ hs t) hb i

/-- Every highest vector in the top quotient under consideration
admits an eigenlift on which the test is nonzero. -/
def TopLifts (W : Weights K Γ Λ) (ρ : Action K Γ V) (m : ℤ) : Prop :=
  ∀ i, ∀ x ∈ Q.space, s x = x → x ∈ W.eig ρ i →
    (∀ u ∈ W.upper, ρ u x - x ∈ Q.norms) → x ∉ P.lower Q →
    W.ht i = m ∧ ∃ y ∈ W.eig ρ i, e y ≠ 0 ∧ x - y ∈ P.lower Q

theorem detect_step {m : ℤ} (up : d.Raises) (hs : Function.Involutive s)
    (kill : ∀ x, e (x+s x) = 0) (he : ∀ g x, e x = 0 → e (ρ g x) = 0)
    (comm : ∀ g x, s (ρ g x) = ρ g (s x)) (hle : P.space ≤ Q.space)
    (bound : ∀ x ∈ P.space, d.Bound (m-1) x)
    (bound' : ∀ x ∈ Q.space, d.Bound m x) (hQ : Weights.Stable ρ Q.space)
    (lifts : P.TopLifts Q e W ρ m) (det : P.Detect e) : Q.Detect e := by
  let S := Q.space ⊓ fixed s ⊓ e.ker
  have hS : Weights.Stable ρ S := by
    intro g x hx
    have h : s x = x := hx.1.2
    exact ⟨⟨hQ g x hx.1.1,(comm g x).trans (congrArg (ρ g) h)⟩,he g x hx.2⟩
  suffices h : S ≤ Q.norms from fun _ hx hf hz => h ⟨⟨hx,hf⟩,hz⟩
  by_contra hn
  obtain ⟨i,x,hx,hnorm,hi,hu⟩ :=
    d.highest_mod up hS (m := m) (fun x h => bound' x h.1.1) hn
  have hl : x ∉ P.lower Q :=
    fun h => hnorm (P.lower_detect Q e hs kill hle det h hx.1.2 hx.2)
  obtain ⟨ht,y,hy,hne,hxy⟩ := lifts i x hx.1.1 hx.1.2 hi hu hl
  have h := P.top_unique Q d bound hQ comm ht ((W.eig ρ i).sub_mem hi hy) hxy
  have hz := Q.norms_zero e kill h
  rw [map_sub, sub_eq_zero] at hz
  exact hne (hz.symm.trans hx.2)

end Stage
end
end CharTwo.Symbol
