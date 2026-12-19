import CharTwo.VertexUpperRadical
import CharTwo.VertexRationalExact

/-!
# Linear spaces of maps in the category of rational modules

The morphism condition is on coactions. It agrees with equivariance
after any extension of scalars, and admits restriction along any group
scheme morphism. No finiteness condition is imposed on the modules.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Bar.FiniteGroup
noncomputable section
set_option autoImplicit false
variable {K A B M N P S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {D : AffineGroup K B}

abbrev NaturalCharacter.line (χ : D.NaturalCharacter) : D.Representation K :=
  χ.groupLike_universal.line

namespace Representation

def homSpace (V : G.Representation M) (W : G.Representation N) : Submodule K (M →ₗ[K] N) where
  carrier := {f | V.Intertwines W f}
  zero_mem' := (intertwines_all _ _ _).mpr fun _ _ => map_zero _
  add_mem' {f g} hf hg := by
    apply (intertwines_all _ _ _).mpr
    intro u m
    rw [LinearMap.add_apply,map_add,(intertwines_all _ _ _).mp hf,
      (intertwines_all _ _ _).mp hg,LinearMap.add_apply]
  smul_mem' c f hf := by
    apply (intertwines_all _ _ _).mpr
    intro u m
    rw [LinearMap.smul_apply,map_smul,(intertwines_all _ _ _).mp hf,LinearMap.smul_apply]

theorem mem_homSpace (V : G.Representation M) (W : G.Representation N) (f : M →ₗ[K] N) :
    f ∈ V.homSpace W ↔ V.Intertwines W f := Iff.rfl

theorem homSpace_test (V : G.Representation M) (W : G.Representation N) (f : M →ₗ[K] N) :
    f ∈ V.homSpace W ↔ V.TestMap W f := intertwines_test _ _ _

namespace HomSpace
variable {V : G.Representation M} {W : G.Representation N} {Y : G.Representation P}

def comp (g : W.homSpace Y) (f : V.homSpace W) : V.homSpace Y :=
  ⟨g.val.comp f.val,(intertwines_all _ _ _).mpr fun u x => by
    rw [LinearMap.comp_apply,(intertwines_all _ _ _).mp g.property,
      (intertwines_all _ _ _).mp f.property,LinearMap.comp_apply]⟩

def id (V : G.Representation M) : V.homSpace V :=
  ⟨LinearMap.id,(intertwines_all _ _ _).mpr fun _ _ => rfl⟩

def restrict (j : D.Hom G) (f : V.homSpace W) : (V.pullAlong j).homSpace (W.pullAlong j) :=
  ⟨f.val,(homSpace_test _ _ _).mpr fun S _ _ b x => by
    rw [W.pull_test,V.pull_test]
    exact (homSpace_test _ _ _).mp f.property S _ x⟩

theorem test (f : V.homSpace W) (g : G.Point S) (x : S ⊗[K] M) :
    W.onTest S g (f.val.baseChange S x) = f.val.baseChange S (V.onTest S g x) :=
  (homSpace_test _ _ _).mp f.property S g x

end HomSpace

end Representation
end
end CharTwo.AffineGroup
