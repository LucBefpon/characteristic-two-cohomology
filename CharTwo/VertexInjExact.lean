import CharTwo.Gorenstein
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Elementary tools for injective dimension

All injectivity assertions are the extension property for arbitrary
modules in the definition of CharTwo.Gorenstein. We use explicit short
exact sequences and their quotients.
-/

noncomputable section
namespace CharTwo.Vertex.Injective

open Bar
set_option autoImplicit false

variable {R U V W E J : Type} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup E] [Module R E]
  [AddCommGroup J] [Module R J] {n : ℕ}

structure Short (i : U →ₗ[R] V) (p : V →ₗ[R] W) : Prop where
  mono : Function.Injective i
  exact : LinearMap.range i = LinearMap.ker p
  epi : Function.Surjective p

namespace Short

variable {i : U →ₗ[R] V} {p : V →ₗ[R] W} (h : Short i p)
include h

theorem zero (x : U) : p (i x) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [← h.exact]
  exact ⟨x,rfl⟩

theorem lift {y : V} (hy : p y = 0) : ∃ x, i x = y := by
  have hm := LinearMap.mem_ker.mpr hy
  rw [← h.exact] at hm
  exact hm

theorem factor (f : V →ₗ[R] E) (hf : ∀ x, f (i x) = 0) :
    ∃ g : W →ₗ[R] E, ∀ y, g (p y) = f y := by
  have he {x y : V} (hxy : p x = p y) : f x = f y := by
    have hx : p (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    obtain ⟨u,hu⟩ := h.lift hx
    exact sub_eq_zero.mp (by rw [← map_sub,← hu,hf])
  choose v hv using h.epi
  let g : W →ₗ[R] E := {
    toFun := fun w => f (v w)
    map_add' := fun a b => by rw [← map_add];exact he (by rw [hv,map_add,hv,hv])
    map_smul' := fun c a => by
      change f (v (c • a)) = c • f (v a)
      rw [← map_smul]
      exact he (by rw [hv,map_smul,hv]) }
  exact ⟨g,fun y => he (hv _)⟩

omit h in
theorem quotient (hi : Function.Injective i) : Short i (LinearMap.range i).mkQ :=
  ⟨hi,(Submodule.ker_mkQ _).symm,Submodule.mkQ_surjective _⟩

theorem resolve (hv : IsInjectiveModule R V) (hw : InjDimLE R n W) : InjDimLE R (n+1) U := by
  rw [InjDimLE]
  exact ⟨V,W,inferInstance,inferInstance,inferInstance,inferInstance,i,p,hv,h.mono,h.exact,h.epi,hw⟩

end Short

theorem resolve_iff : InjDimLE R (n+1) U ↔
    ∃ (V W : Type) (_ : AddCommGroup V) (_ : AddCommGroup W) (_ : Module R V) (_ : Module R W)
      (i : U →ₗ[R] V) (p : V →ₗ[R] W),
      IsInjectiveModule R V ∧ Short i p ∧ InjDimLE R n W := by
  constructor
  · intro h
    rw [InjDimLE] at h
    obtain ⟨V,W,a,b,c,d,i,p,hv,hi,he,hp,hw⟩ := h
    exact ⟨V,W,a,b,c,d,i,p,hv,⟨hi,he,hp⟩,hw⟩
  rintro ⟨V,W,a,b,c,d,i,p,hv,hs,hw⟩
  exact hs.resolve hv hw

theorem prod (he : IsInjectiveModule R E) (hj : IsInjectiveModule R J) :
    IsInjectiveModule R (E × J) := by
  intro X Y _ _ _ _ f hf g
  obtain ⟨a,ha⟩ := he f hf ((LinearMap.fst R E J).comp g)
  obtain ⟨b,hb⟩ := hj f hf ((LinearMap.snd R E J).comp g)
  exact ⟨a.prod b,LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun ha x) (LinearMap.congr_fun hb x)⟩

theorem equiv (e : U ≃ₗ[R] V) (h : InjDimLE R n V) : InjDimLE R n U := by
  cases n with
  | zero =>
    rw [InjDimLE] at h ⊢
    exact h.retract e.toLinearMap e.symm.toLinearMap e.symm_apply_apply
  | succ n =>
    obtain ⟨E,W,a,b,c,d,i,p,hv,hs,hw⟩ := resolve_iff.mp h
    have he : Short (i.comp e.toLinearMap) p := by
      refine ⟨hs.mono.comp e.injective,?_,hs.epi⟩
      rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,hs.exact]
    exact he.resolve hv hw

theorem extend_bound (h : InjDimLE R n U) : InjDimLE R (n+1) U := by
  induction n generalizing U with
  | zero =>
    rw [InjDimLE] at h
    let Z := Fin 0 → R
    have hz : IsInjectiveModule R Z := by
      intro X Y _ _ _ _ f hf g
      exact ⟨0,LinearMap.ext fun _ => Subsingleton.elim _ _⟩
    have hs : Short (LinearMap.id : U →ₗ[R] U) (0 : U →ₗ[R] Z) :=
      ⟨fun _ _ h => h,by rw [LinearMap.range_id,LinearMap.ker_zero],
        fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
    exact hs.resolve h (by rw [InjDimLE];exact hz)
  | succ n ih =>
    obtain ⟨E,W,a,b,c,d,i,p,hv,hs,hw⟩ := resolve_iff.mp h
    exact hs.resolve hv (ih hw)

end CharTwo.Vertex.Injective
