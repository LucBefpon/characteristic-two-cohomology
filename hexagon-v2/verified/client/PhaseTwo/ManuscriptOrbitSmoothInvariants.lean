import PhaseTwo.ManuscriptOrbitSmoothLines
import CharTwo.SymbolTorusAverage

/-!
# Linear tests for membership in the invariant ring

An invariant linear form kills every bracket with a null vector.
Taking its component at a signed root preserves this property. Thus a
root coordinate which is not invariant has zero linear coefficient
on every invariant function along the corresponding root line.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity


def Kills (G : AffineGroup K A) (f : G.lie →ₗ[K] K) : Prop :=
  ∀ (x : Null G) (v : G.lie), f (G.model.ad x.val v) = 0

omit [IsAlgClosed K] in
theorem deriv_lin (red : G.Reductive) (x : Null G) (v : G.lie) (f : G.lie →ₗ[K] K) :
    ev x ((G.coneAction red.smooth).deriv v (lin G f)) = f (G.model.ad x.val v) := by
  obtain ⟨a,rfl⟩ := G.jetCovector_surjective f
  exact coneDifferential_linear red.smooth _ x.property v a

omit [IsAlgClosed K] in
theorem invariant_iff (red : G.Reductive) (f : G.Cone) :
    f ∈ Set.range (evalExt red) ↔ ∀ v : G.lie, (G.coneAction red.smooth).deriv v f = 0 := by
  rw [← (G.coneAction red.smooth).first_deriv]
  constructor
  · rintro ⟨x,rfl⟩
    exact (red.extEvaluation x).property
  intro h
  obtain ⟨x,hx⟩ := red.extEvaluation.surjective ⟨f,h⟩
  exact ⟨x,congrArg Subtype.val hx⟩

theorem linear_iff (red : G.Reductive) (f : G.lie →ₗ[K] K) :
    lin G f ∈ Set.range (evalExt red) ↔ Kills G f := by
  rw [invariant_iff]
  constructor
  · intro h x v
    rw [← deriv_lin red,h,map_zero]
  intro h v
  apply Ground.cone_ext
  intro x
  exact (deriv_lin red x v f).trans ((h x v).trans (map_zero (ev x)).symm)

theorem linear_part (red : G.Reductive) (z : G.FirstExt) :
    ∃ f : G.lie →ₗ[K] K, Kills G f ∧ ∀ x : Null G,
      coeffAt x 1 (evalExt red z) = f x.val := by
  obtain ⟨f,hf⟩ := linear_term (evalExt red z)
  refine ⟨f,(linear_iff red f).mp ?_,fun x => ?_⟩
  · rw [← hf,coneProj_evalExt]
    exact ⟨_,rfl⟩
  exact (congrArg (ev x) hf).trans (ev_lin x _)

theorem Axes.project_kills (P : Axes d) (i : d.signedRoots)
    {f : G.lie →ₗ[K] K} (hf : Kills G f) (hn : f (d.signedVector i) ≠ 0) :
    Kills G (P.coor i) := by
  intro x v
  have he := d.extract_value d.adSplit i.val f (G.model.ad x.val v)
  have hz : (fun t => f (G.localAction (F.T.τ t) (G.model.ad x.val v))) = 0 := by
    funext t
    change f (localAd _ _) = 0
    rw [← localAd_ad]
    exact hf ⟨_,by rw [localAd_sq,x.property,map_zero]⟩ _
  rw [hz,map_zero] at he
  change 0 = f (d.weightProj i.val (G.model.ad x.val v)) at he
  rw [P.projected,map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hn

def Axes.axis (P : Axes d) (i : d.signedRoots) : Null G :=
  ⟨d.signedVector i,P.zero_square i⟩

theorem Axes.no_linear_term (P : Axes d) (red : G.Reductive) (i : d.signedRoots)
    (hi : ¬ Kills G (P.coor i)) (z : G.FirstExt) :
    coeffAt (P.axis i) 1 (evalExt red z) = 0 := by
  obtain ⟨f,hf,he⟩ := linear_part red z
  rw [he]
  exact by_contra fun hn => hi (P.project_kills i hf hn)

end PhaseTwo.ManuscriptOrbit.Smooth
