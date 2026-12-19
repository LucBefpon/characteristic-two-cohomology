import CharTwo.SymbolPairLattices
import CharTwo.VertexSchemeB

/-!
# Comparing arbitrary rational modules over isomorphic groups

A linear equivalence across a group isomorphism is equivariant on
all test algebras if it is so on dense field points. It transports
the entire weight space and the increasing height filtration,
including on infinite-dimensional rational modules.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)
open scoped TensorProduct

variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {X : G.Representation N} {Y : H.Representation M} {u : M ≃ₗ[K] N}

def Intertwines (X : G.Representation N) (Y : H.Representation M) (u : M ≃ₗ[K] N) : Prop :=
  ∀ g : G.Point K, ∀ x, X.onPoints g (u x) = u (Y.onPoints (i.hom.point g) x)

variable {i}

namespace Intertwines

variable (h : i.Intertwines X Y u)
include h

theorem coact (hd : G.separating) (x : M) :
    X.coact (u x) = TensorProduct.map u.toLinearMap i.hom.pull.toLinearMap (Y.coact x) := by
  apply hd.tensor
  intro g
  refine (h g x).trans ?_
  change u (Bar.FiniteGroup.slice (i.hom.point g).eval.toLinearMap (Y.coact x)) = _
  generalize Y.coact x = t
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => simp only [map_add,ht,hr]
  | tmul y a =>
    rw [TensorProduct.map_tmul,Bar.FiniteGroup.slice_simple,Bar.FiniteGroup.slice_simple,map_smul]
    rfl

theorem test (hd : G.separating) {S : Type} [CommRing S] [Algebra K S] (g : G.Point S)
    (x : S ⊗[K] M) :
    X.onTest S g (u.toLinearMap.baseChange S x) =
      u.toLinearMap.baseChange S (Y.onTest S (i.hom.point g) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s x =>
    rw [LinearMap.baseChange_tmul,Representation.onTest_tmul,Representation.onTest_tmul,
      LinearEquiv.coe_coe,h.coact hd,map_smul]
    apply congrArg (s • ·)
    generalize Y.coact x = t
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => simp only [map_add,ht,hr]
    | tmul y a =>
      rw [TensorProduct.map_tmul,Representation.specialize_tmul,Representation.specialize_tmul,
        LinearMap.baseChange_tmul]
      rfl

theorem reverse : i.reverse.Intertwines Y X u.symm := by
  intro g x
  apply u.injective
  change u (Y.onPoints g (u.symm x)) = u (u.symm (X.onPoints (i.inv.point g) x))
  have e := h (i.inv.point g) (u.symm x)
  rw [i.hom_point,u.apply_symm_apply] at e
  rw [u.apply_symm_apply,e]

end Intertwines

theorem submodule_map (u : M ≃ₗ[K] N) {U : Submodule K M} {V : Submodule K N}
    (h : ∀ x, u x ∈ V ↔ x ∈ U) : U.map u.toLinearMap = V := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext y
  obtain ⟨x,rfl⟩ := u.surjective y
  rw [Submodule.mem_comap,LinearEquiv.coe_coe,u.symm_apply_apply,h]

namespace Alignment

variable [Infinite K] {F : G.Flag} {J : H.Flag} (c : i.Alignment F J)
    (b : F.Data) (d : J.Data) (h : i.Intertwines X Y u)

include h in
theorem weight (a : J.P) (x : M) : u x ∈ b.weight X (c.e a) ↔ x ∈ d.weight Y a := by
  rw [Flag.Data.weight,Flag.Data.weight,b.eig_iff,d.eig_iff]
  constructor
  · intro hw v
    apply u.injective
    rw [c.push,← h,map_smul,hw,character_pull]
    exact congrArg (fun z => (character z v : K) • u x) (c.e.symm_apply_apply a)
  intro hw t
  rw [h,c.pull,hw,map_smul,c.character_eq]

include h in
theorem scheme_weight (a : J.P) (x : M) :
    u x ∈ b.schemeWeight X (c.e a) ↔ x ∈ d.schemeWeight Y a := by
  rw [b.schemeWeight_eq,d.schemeWeight_eq,c.weight b d h]

def weightEquiv (a : J.P) (h : i.Intertwines X Y u) :
    d.schemeWeight Y a ≃ₗ[K] b.schemeWeight X (c.e a) :=
  u.ofSubmodules _ _ (submodule_map u (c.scheme_weight b d h a))

include c h in
theorem W (m : ℤ) (x : M) : u x ∈ b.W X m ↔ x ∈ d.W Y m := by
  constructor
  · intro hx
    let S := (b.W X m).comap u.toLinearMap
    have hs : Symbol.Weights.Stable Y.onPoints S := by
      intro g y hy
      change u (Y.onPoints g y) ∈ b.W X m
      rw [← i.hom_point g,← h]
      exact (b.split X).level_stable _ _ _ hy
    apply d.W_maximal Y hs _ (show x ∈ S from hx)
    intro a y hy hw hn
    rw [← c.height b d a]
    exact b.W_weight X hy ((c.weight b d h a y).mpr hw) (u.map_ne_zero_iff.mpr hn)
  intro hx
  let S := (d.W Y m).map u.toLinearMap
  have hs : Symbol.Weights.Stable X.onPoints S := by
    rintro g _ ⟨y,hy,rfl⟩
    exact ⟨_,(d.split Y).level_stable _ (i.hom.point g) _ hy,(h g y).symm⟩
  apply b.W_maximal X hs _ (show u x ∈ S from ⟨x,hx,rfl⟩)
  rintro a _ ⟨y,hy,rfl⟩ hw hn
  obtain ⟨a,rfl⟩ := c.e.surjective a
  rw [c.height b d]
  exact d.W_weight Y hy ((c.weight b d h a y).mp hw) (u.map_ne_zero_iff.mp hn)

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
