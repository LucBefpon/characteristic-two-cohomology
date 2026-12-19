import CharTwo.VertexStageFixed

/-!
# The canonical shift for the action constructed from Ext stages

Multiplication by a point-fixed generator is a rational equivalence
in every degree. The target coaction is the one recovered directly
from a detecting Ext stage.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct AffineGroup
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ}
    {X : G.AlgebraAction R} {h : Graded U X} {D : ℕ} {p : ℤ} {w : Omega U D p}

def generatorEquiv (hw : Generates w) (i : ℤ) : U.space i ≃ₗ[K] LimitDual U D (i+p) :=
  (hw.equiv i).trans (dualEquiv U D (i+p))

theorem generatorEquiv_apply (hw : Generates w) (i : ℤ) (a : U.space i) :
    generatorEquiv hw i a = limitMul a (dualEquiv U D p w) := dualEquiv_mul a w

theorem generator_point (hw : Generates w) (hg : ∀ g, h.omegaAction D p g w = w)
    (i : ℤ) (g : G.Point K) (a : U.space i) :
    limitAction h D (i+p) g (generatorEquiv hw i a) =
      generatorEquiv hw i (h.scalar g i a) := by
  change limitAction h D (i+p) g (dualEquiv U D (i+p) (omegaMul a w)) = _
  rw [←dualEquiv_action,h.omegaAction_scale,hg]
  rfl

namespace Tower
variable [CharP K 2] [IsNoetherianRing R] [Module.Finite K (U.space 0)]
    (Y : Tower h) (L : Internal U) (hd : G.separating)

theorem generator_test (hw : Generates w) (hg : ∀ g, h.omegaAction D p g w = w)
    (i : ℤ) [Module.Finite K (LocalCohomology U D (-(i+p)))] :
    (Y.limit L hd D (i+p)).TestMap X.rep
      ((U.space i).subtype.comp (generatorEquiv hw i).symm.toLinearMap) := by
  apply test hd
  intro g x
  obtain ⟨a,rfl⟩ := (generatorEquiv hw i).surjective x
  rw [Y.limit_point,generator_point hw hg,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,X.act_rep]
  rfl

theorem generator_fixed (hg : ∀ g, h.omegaAction D p g w = w)
    [Module.Finite K (LocalCohomology U D (-p))] :
    Fixed (Y.limit L hd D p) (dualEquiv U D p w) :=
  Y.fixed_limit L hd fun g => (dualEquiv_action h g w).symm.trans (congrArg _ (hg g))

omit [Module.Finite K (U.space 0)] in
include Y L hd in
theorem rational_shift (hf : ∀ i, Module.Finite K (U.space i))
    (hs : h.FixedGenerator D p) : Direct.RationalShift h D p := by
  obtain ⟨w,hw,hg⟩ := hs
  let ht (j : ℤ) := finite_top U hw hf j
  have hw' := Y.generator_fixed L hd hg
  refine ⟨dualEquiv U D p w,Y.limit L hd D p,?_,hw'.1,hw'.2,fun i => ?_⟩
  · rw [Y.limit_point]
    intro _ _
    rfl
  let := hf i
  exact ⟨Module.Finite.equiv (generatorEquiv hw i),generatorEquiv hw i,Y.limit L hd D (i+p),
    generatorEquiv_apply hw i,by rw [Y.limit_point];intro _ _;rfl,Y.generator_test L hd hw hg i⟩

end Tower
end
end CharTwo.Canonical.Stage
