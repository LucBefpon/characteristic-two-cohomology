import PhaseTwo.ManuscriptOrbitLieAllFibers

/-!
# The embedded tangent at zero and displacements of fibers

The tangent of a Lie orbit closure at zero is the linear span of
its orbit. Consequently every difference of points in any fiber
has its scalar coefficients in the vertical tangent at zero.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.AstraSprint.TheoremD _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen

open _root_.PhaseTwo.ManuscriptOrbit.Translation (quotientIncl quotient_iff
  quotientIncl_iff quotientIncl_injective)
open _root_.PhaseTwo.Span

def vertical (redY : Y.Reductive) (y : Null Y) (π : Y.Hom G) : Submodule K Y.lie :=
  (lieDifferential redY y).range ⊓ π.tangent.ker

def obs (redY : Y.Reductive) (y : Null Y) (p : ordinary redY y →ₐ[K] R) :
    Module.Dual K Y.lie →ₗ[K] R := values (p.comp (pull redY y).rangeRestrict)

omit [IsAlgClosed K] in
theorem obs_ext {p p' : ordinary redY y →ₐ[K] R} (h : obs redY y p = obs redY y p') :
    p = p' := by
  apply AlgHom.ext
  intro a
  obtain ⟨b,rfl⟩ := (pull redY y).rangeRestrict_surjective a
  exact DFunLike.congr_fun (values_ext h) b

theorem projected_point (red : G.Reductive) (redY : Y.Reductive)
    (he : lieImage π y = x) (p : ordinary redY y →ₐ[K] R) :
    (p.comp (projection red redY he)).comp (pull red x).rangeRestrict =
      (p.comp (pull redY y).rangeRestrict).comp π.pullN := by
  apply AlgHom.ext
  intro b
  exact congrArg p (Subtype.ext (pull_map red redY he b).symm)

theorem projected_obs (red : G.Reductive) (redY : Y.Reductive)
    (he : lieImage π y = x) (p : ordinary redY y →ₐ[K] R) (b : Module.Dual K G.lie) :
    obs red x (p.comp (projection red redY he)) b = obs redY y p (b.comp π.tangent) := by
  rw [obs,projected_point,values_pull]
  rfl

theorem obs_kernel (red : G.Reductive) (redY : Y.Reductive)
    (he : lieImage π y = x) (hπ : CentralIsogeny π) {p p' : ordinary redY y →ₐ[K] R}
    (h : p.comp (projection red redY he) = p'.comp (projection red redY he)) :
    KernelOne π (obs redY y p - obs redY y p') := by
  apply ManuscriptLate.ConeDescent.difference redY hπ
  rw [← projected_point red redY he,← projected_point red redY he,h]

theorem linear_zero (redY : Y.Reductive) (y : Null Y) (f : Module.Dual K Y.lie)
    (hf : ∀ g, f (localAd g y.val) = 0) : linearValue redY y f = 0 := by
  apply Y.separating_of_smooth redY.smooth
  intro g
  rw [linearValue,pull_apply,coneEval_poly,Restricted.atVector_linear,map_zero]
  exact hf g

omit [Algebra.FiniteType K C] in
theorem vertical_upper (redY : Y.Reductive) (y : Null Y)
    {p p' : ordinary redY y →ₐ[K] R}
    (hk : KernelOne π (obs redY y p - obs redY y p')) :
    first (vertical redY y π) (obs redY y p - obs redY y p') := by
  refine ⟨fun l => ⟨?_,coeff_kernel hk l⟩,hk.2⟩
  rw [lie_image,closure_span redY]
  apply orbit_test
  intro f hf
  have hz : (pull redY y).rangeRestrict (Y.polyD.restrict (Y.model.linear f)) = 0 :=
    Subtype.ext (linear_zero redY y f hf)
  rw [coeff_apply,LinearMap.sub_apply,obs,obs,values_apply,values_apply,
    AlgHom.comp_apply,AlgHom.comp_apply,hz,map_zero,map_zero,sub_self,map_zero]

omit [Algebra.FiniteType K C] in
theorem vertical_lower (hb : Bounds redY π y F w) : minus π F w ≤ vertical redY y π := by
  intro v hv
  refine ⟨?_,hv.1⟩
  rw [lie_image,closure_span redY]
  obtain ⟨u,hu⟩ := hb.lower hv
  apply orbit_test
  intro f hf
  rw [← hu,← differential redY,linear_zero redY y f hf,map_zero]

end PhaseTwo.ManuscriptOrbit.LieTranslation
