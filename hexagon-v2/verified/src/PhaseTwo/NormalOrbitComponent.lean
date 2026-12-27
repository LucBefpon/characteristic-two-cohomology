import PhaseTwo.NormalOrbitScheme
import PhaseTwo.NormalOrbitRational

/-! # Orbit coordinates evaluated on arbitrary scalar tests -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.Isomorphism (H.extendField E)}
    {s : Split d W m} {a : Decomposition V P Q}

namespace Grouped
variable (g : Grouped j s a) (u : a.I)

open HeightField TensorProduct.AlgebraTensorModule

variable {R : Type} [CommRing R] [Algebra K R] [Algebra E R] [IsScalarTower K E R]

def extendedComponent (i : {l : ↥s.support // g.index l = u}) (R : Type)
    [CommRing R] [Algebra K R] [Algebra E R] [IsScalarTower K E R] :
    R ⊗[K] a.space u →ₗ[R] R ⊗[E] induced d i.val.val.val :=
  ((g.component u i).baseChange R).comp (cancelBaseChange K E R R (a.space u)).symm.toLinearMap

theorem extendedComponent_tmul (i : {l : ↥s.support // g.index l = u}) (r : R) (x : a.space u) :
    g.extendedComponent u i R (r ⊗ₜ[K] x) = r ⊗ₜ[E] g.extension u ((1 : E) ⊗ₜ[K] x) i := by
  rw [extendedComponent,LinearMap.comp_apply,LinearEquiv.coe_coe,cancelBaseChange_symm_tmul,
    LinearMap.baseChange_tmul]
  rfl

theorem component_test {T : H.Representation (a.space u)}
    (hT : T.TestMap a.pair.layer (a.space u).subtype)
    (i : {l : ↥s.support // g.index l = u}) (h : G.Point R) (x : R ⊗[K] a.space u) :
    (s.cells.act i.val).onTest R h (g.extendedComponent u i R x) =
      g.extendedComponent u i R (T.onTest R (H.restrictPoint E R (j.hom.point h)) x) := by
  obtain ⟨U,_,hu,hc⟩ := g.extension_test u hT
  let p : Change j T U :=
    ⟨LinearEquiv.refl E _,fun θ z => by rw [hu,LinearEquiv.refl_apply,
      LinearMap.baseChange_tmul,LinearEquiv.refl_apply]⟩
  have he (x : R ⊗[K] a.space u) :
      g.extendedComponent u i R x = (g.component u i).baseChange R (layerIso p R x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul c x =>
      rw [g.extendedComponent_tmul,layerIso_tmul,LinearMap.baseChange_tmul]
      rfl
  rw [he,he,hc i,layer_test]

end Grouped
end PhaseTwo.NormalOrbit
