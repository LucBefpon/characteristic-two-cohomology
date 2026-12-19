import CharTwo.VertexStageGenerator

/-!
# The original canonical module as dual of a rational direct limit

Dualize the local cohomology representation obtained from the Ext
diagram. In particular its action is determined before invoking the
invariance of any generator.
-/
namespace CharTwo.Canonical.Stage.Tower
noncomputable section
open Direct AffineGroup
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ}
    {X : G.AlgebraAction R} {h : Graded U X} (Y : Tower h) (L : Internal U)
    (hd : G.separating) (D : ℕ) (p : ℤ) [Module.Finite K (LocalCohomology U D (-p))]

def omegaRep : G.Representation (Omega U D p) :=
  contra hd (Y.cohomology D (-p))

theorem omega_point (g : G.Point K) (w : Omega U D p) :
    (Y.omegaRep hd D p).onPoints g w = h.omegaAction D p g w := by
  apply LinearMap.ext
  intro x
  exact (contra_point hd (Y.cohomology D (-p)) g w x).trans
    (congrArg w (Y.local_point _ _ g⁻¹ x))

theorem omega_unique (W : G.Representation (Omega U D p))
    (hw : ∀ g x, W.onPoints g x = h.omegaAction D p g x) : W = Y.omegaRep hd D p :=
  Representation.equals_on_points hd fun g w => (hw g w).trans (Y.omega_point hd D p g w).symm

variable [CharP K 2] [IsNoetherianRing R] [Module.Finite K (U.space 0)]

theorem omega_limit :
    (Y.omegaRep hd D p).TestMap (Y.limit L hd D p) (dualEquiv U D p).toLinearMap :=
  Y.dual_comparison L hd D p

theorem limit_omega :
    (Y.limit L hd D p).TestMap (Y.omegaRep hd D p) (dualEquiv U D p).symm.toLinearMap := by
  apply test hd
  intro g x
  obtain ⟨w,rfl⟩ := (dualEquiv U D p).surjective x
  simp only [LinearEquiv.coe_coe,Y.omega_point,Y.limit_point,←dualEquiv_action,
    LinearEquiv.symm_apply_apply]

omit [Module.Finite K (LocalCohomology U D (-p))] in
include L in
theorem omega_test {w : Omega U D p} (hw : Generates w)
    (hg : ∀ g, h.omegaAction D p g w = w) (i : ℤ)
    [Module.Finite K (LocalCohomology U D (-(i+p)))] :
    (Y.omegaRep hd D (i+p)).TestMap X.rep
      ((U.space i).subtype.comp (hw.equiv i).symm.toLinearMap) := by
  have he := compose_test (Y.generator_test L hd hw hg i) (Y.omega_limit L hd D (i+p))
  have e : ((U.space i).subtype.comp (generatorEquiv hw i).symm.toLinearMap).comp
      (dualEquiv U D (i+p)).toLinearMap =
      (U.space i).subtype.comp (hw.equiv i).symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp only [generatorEquiv,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_trans_apply,LinearEquiv.symm_apply_apply]
  rwa [e] at he

omit [Module.Finite K (LocalCohomology U D (-p))] [Module.Finite K (U.space 0)] in
include Y L hd in
theorem original (hf : ∀ i, Module.Finite K (U.space i)) (hs : h.FixedGenerator D p) :
    h.RationalShift D p := by
  obtain ⟨w,hw,hg⟩ := hs
  let ht (j : ℤ) := finite_top U hw hf j
  have hw' : Fixed (Y.omegaRep hd D p) w :=
    fixed_of_points hd fun g => (Y.omega_point hd D p g w).trans (hg g)
  exact ⟨w,hw,Y.omegaRep hd D p,Y.omega_point hd D p,hw'.1,hw'.2,fun i =>
    ⟨Module.Finite.equiv (hw.equiv i),Y.omegaRep hd D (i+p),Y.omega_point hd D (i+p),
      Y.omega_test L hd D p hw hg i⟩⟩

end
end CharTwo.Canonical.Stage.Tower
