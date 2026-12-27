import RatPoints

/-!
# Morphisms, injectives and fixed vectors for natural actions

The input conditions involve only R-points and base-changed vector
spaces. In particular injectivity quantifies over these same actions,
with no coaction data required of the user.
-/

noncomputable section
namespace CharTwo.RatCoh.PointRep
open AffineGroup Bar.Alternate Bar.FiniteGroup
open AffineGroup.Representation
open scoped TensorProduct
set_option autoImplicit false

variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {G : AffineGroup K A} (X : PointRep G M) (Y : PointRep G N)

def bundle : Rep G where
  space := M
  rep := X.comodule

def Equivariant (f : M →ₗ[K] N) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (z : S ⊗[K] M),
    Y.act S g (f.baseChange S z) = f.baseChange S (X.act S g z)

theorem equivariant_iff (f : M →ₗ[K] N) :
    X.Equivariant Y f ↔ X.comodule.Intertwines Y.comodule f := by
  rw [intertwines_test]
  change _ ↔ (ofComodule X.comodule).Equivariant (ofComodule Y.comodule) f
  rw [ofComodule_comodule, ofComodule_comodule]

def Injective : Prop :=
  ∀ {U W : Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (Y : PointRep G U) (Z : PointRep G W) (j : U →ₗ[K] W), Y.Equivariant Z j →
    Function.Injective j → ∀ f : U →ₗ[K] M, Y.Equivariant X f →
      ∃ g : W →ₗ[K] M, Z.Equivariant X g ∧ g.comp j = f

theorem injective_iff : X.Injective ↔ IsInjective G X.comodule := by
  constructor
  · intro h U W _ _ _ _ V W' j hj hm f hf
    have a : (ofComodule V).Equivariant (ofComodule W') j := by
      rw [equivariant_iff, coaction_ofComodule, coaction_ofComodule]
      exact hj
    have b : (ofComodule V).Equivariant X f := by
      rw [equivariant_iff, coaction_ofComodule]
      exact hf
    obtain ⟨g, hg, e⟩ := h _ _ j a hm f b
    rw [equivariant_iff, coaction_ofComodule] at hg
    exact ⟨g, hg, e⟩
  · intro h U W _ _ _ _ V W' j hj hm f hf
    obtain ⟨g, hg, e⟩ := h _ _ j ((equivariant_iff _ _ _).mp hj) hm f
      ((equivariant_iff _ _ _).mp hf)
    exact ⟨g, (equivariant_iff _ _ _).mpr hg, e⟩

def IsFixed (x : M) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
    X.act S g (1 ⊗ₜ[K] x) = 1 ⊗ₜ[K] x

theorem fixed_iff (x : M) : X.IsFixed x ↔ x ∈ fixed X.bundle := by
  constructor
  · intro h
    change TensorProduct.comm K A M (X.act A G.generic (1 ⊗ₜ[K] x)) = x ⊗ₜ[K] (1 : A)
    rw [h A G.generic, TensorProduct.comm_tmul]
  · intro h S _ _ g
    change X.coaction x = x ⊗ₜ[K] (1 : A) at h
    rw [← X.recover, h, specialize_tmul, AlgHom.toLinearMap_apply, map_one]

def invariants : Submodule K M where
  carrier := {x | X.IsFixed x}
  zero_mem' := (X.fixed_iff 0).mpr (Submodule.zero_mem _)
  add_mem' hx hy := (X.fixed_iff _).mpr ((fixed X.bundle).add_mem
    ((X.fixed_iff _).mp hx) ((X.fixed_iff _).mp hy))
  smul_mem' c _ hx := (X.fixed_iff _).mpr ((fixed X.bundle).smul_mem c ((X.fixed_iff _).mp hx))

theorem invariants_eq : X.invariants = (show Submodule K M from fixed X.bundle) :=
  SetLike.ext fun x => X.fixed_iff x

theorem map_fixed {X : PointRep G M} {Y : PointRep G N} {f : M →ₗ[K] N}
    (hf : X.Equivariant Y f) {x : M} (hx : X.IsFixed x) : Y.IsFixed (f x) := by
  intro S _ _ g
  rw [← LinearMap.baseChange_tmul, hf S g, hx S g]

end CharTwo.RatCoh.PointRep

#print axioms CharTwo.RatCoh.PointRep.equivariant_iff
#print axioms CharTwo.RatCoh.PointRep.injective_iff
#print axioms CharTwo.RatCoh.PointRep.invariants_eq
