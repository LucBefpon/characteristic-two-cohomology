import CharTwo.VertexExtComplex

/-!
# Two standard tests for the Gorenstein assertion

In addition to the uniform local criterion, the global self-injective
dimension bound is equivalent to vanishing of positive high Ext against
the ring for every source module. Use the ordinary coinduced resolution,
whose injectivity and exactness were established before taking any
homogeneous components.
-/

noncomputable section
namespace CharTwo
set_option autoImplicit false
open Canonical Bar

variable (K R : Type) [Field K] [CharP K 2] [CommRing R] [Algebra K R]

namespace Canonical

theorem split_iff (n : ℕ) :
    IsInjectiveModule R (cosyzygy K R n) ↔
      ∃ s : cosyzygy K R (n+1) →ₗ[R] I K R (n+1),
        ∀ x, differential K R (n+1) (s x) = x.val := by
  let Y := cosyzygy K R n
  let p := (differential K R (n+1)).rangeRestrict
  have sh := short K R n
  constructor
  · intro h
    obtain ⟨r,hr⟩ := h Y.subtype sh.mono LinearMap.id
    have er (x : Y) : r (Y.subtype x) = x := LinearMap.congr_fun hr x
    obtain ⟨s,hs⟩ := sh.factor (LinearMap.id - Y.subtype.comp r) (fun x => by
      rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,er,Submodule.subtype_apply,sub_self])
    refine ⟨s,fun x => ?_⟩
    obtain ⟨y,rfl⟩ := sh.epi x
    have he : p (s (p y)) = p y := by
      rw [show s (p y) = _ from hs y,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
        map_sub,show p (Y.subtype (r y)) = 0 from sh.zero _,sub_zero]
    exact congrArg Subtype.val he
  rintro ⟨s,hs⟩
  have he (x : cosyzygy K R (n+1)) : p (s x) = x := Subtype.ext (hs x)
  let r := LinearMap.id (R := R) (M := I K R (n+1)) - s.comp p
  have hm (y : I K R (n+1)) : r y ∈ Y := by
    change r y ∈ LinearMap.range (differential K R n)
    rw [Canonical.exact,LinearMap.mem_ker]
    have e : p (r y) = 0 := by
      rw [show r = _ from rfl,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
        map_sub,he,sub_self]
    exact congrArg Subtype.val e
  apply IsInjectiveModule.retract (injective K R n) Y.subtype (r.codRestrict Y hm)
  intro x
  apply Subtype.ext
  change x.val - s (p (Y.subtype x)) = x.val
  rw [show p (Y.subtype x) = 0 from sh.zero _,map_zero,sub_zero]

theorem test_ext (n : ℕ) :
    InjDimLE R n R ↔ ∀ (X : Type) [AddCommGroup X] [Module R X],
      Subsingleton (Ext K R X (n+1)) := by
  have h : InjDimLE R n R ↔ IsInjectiveModule R (cosyzygy K R n) := dimension_shift K R n 0
  rw [h,split_iff]
  constructor
  · rintro ⟨s,hs⟩ X _ _
    apply ext_zero_iff.mpr
    intro z hz
    have hm (x : X) : z x ∈ cosyzygy K R (n+1) := by
      rw [cosyzygy,Canonical.exact,LinearMap.mem_ker]
      exact hz x
    exact ⟨s.comp (z.codRestrict _ hm),fun x => hs _⟩
  intro e
  let Y := cosyzygy K R (n+1)
  apply (ext_zero_iff.mp (e Y)) Y.subtype
  intro y
  have hy : y.val ∈ cosyzygy K R (n+1) := y.property
  rw [cosyzygy,Canonical.exact,LinearMap.mem_ker] at hy
  exact hy

theorem high_ext (n : ℕ) :
    InjDimLE R n R ↔ ∀ q : ℕ, n < q → ∀ (X : Type) [AddCommGroup X] [Module R X],
      Subsingleton (Ext K R X q) := by
  constructor
  · intro h q hq
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    apply (test_ext K R m).mp
    have hm : n ≤ m := by omega
    clear hq
    induction m,hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact Vertex.Injective.extend_bound ih
  intro h
  exact (test_ext K R n).mpr (h _ (Nat.lt_succ_self _))

end Canonical

theorem gorenstein_iff_ext :
    Gorenstein R ↔ IsNoetherianRing R ∧ ∃ n : ℕ, ∀ q : ℕ, n < q →
      ∀ (X : Type) [AddCommGroup X] [Module R X], Subsingleton (Canonical.Ext K R X q) :=
  and_congr_right fun _ => exists_congr (high_ext K R)

end CharTwo
