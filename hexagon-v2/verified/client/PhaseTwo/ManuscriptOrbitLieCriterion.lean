import PhaseTwo.ManuscriptOrbitLieVertical

/-!
# The tangent criterion and the normality criterion on the Lie side

The forward implication tests actual dual-number points at zero.
The converse uses the fact that any displacement in a fiber is
contained in the vertical tangent there.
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

open CharTwo.AffineGroup.OrbitRank

def originJet (redY : Y.Reductive) (y : Null Y) (a : tangentSpace (lieOrigin redY y)) :
    ordinary redY y →ₐ[K] Trunc K 2 :=
  (germ a).comp (identify redY y).symm.toAlgHom

theorem jet_value (redY : Y.Reductive) (y : Null Y) (a : tangentSpace (lieOrigin redY y))
    (f : Module.Dual K Y.lie) :
    obs redY y (originJet redY y a) f = Chart.term 0 (f (lieDifferential redY y a)) := by
  rw [obs,values_apply,AlgHom.comp_apply,originJet,← identify_restrict,AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply,lieDifferential_apply]
  change Chart.term (lieOrigin redY y (lieRestrict y (Y.model.linear f))) _ = _
  rw [lieOrigin_apply,Restricted.atVector_linear,map_zero]
  rfl

namespace Mark
variable (m : Mark red redY π x y F w)

include m

theorem same_fiber {p p' : ordinary redY y →ₐ[K] R} :
    p.comp (quotientIncl (fiber red π x).incl (ordinary redY y)) =
      p'.comp (quotientIncl (fiber red π x).incl (ordinary redY y)) ↔
    first (minus π F w) (obs redY y p - obs redY y p') := by
  constructor
  · intro h
    obtain ⟨u,⟨hu,he⟩,_⟩ := m.ordinary_torsor.transit p' p h
    change obs redY y p = obs redY y p' + u at he
    rwa [sub_eq_iff_eq_add'.mpr he]
  intro h
  obtain ⟨r,⟨hr,he⟩,_⟩ := m.ordinary_torsor.translate p' _ h
  have hh : obs redY y r = obs redY y p := hr.trans (sub_eq_iff_eq_add'.mp rfl).symm
  rwa [obs_ext hh] at he

theorem tangent_necessary (hs : Function.Surjective (birational red redY m.related m.isogeny)) :
    vertical redY y π ≤ minus π F w := by
  rintro v ⟨⟨a,rfl⟩,hv⟩
  let p := originJet redY y a
  let p' := originJet redY y 0
  have h : p.comp (projection red redY m.related) = p'.comp (projection red redY m.related) := by
    apply obs_ext
    apply LinearMap.ext
    intro f
    rw [projected_obs,projected_obs]
    dsimp only [p,p']
    rw [jet_value,jet_value,LinearMap.comp_apply,LinearMap.mem_ker.mp hv,map_zero,map_zero,
      map_zero]
  rw [← factorization red redY m.related m.isogeny] at h
  have hd : first (minus π F w) (obs redY y p - obs redY y p') := by
    apply m.same_fiber.mp
    apply AlgHom.ext
    intro b
    obtain ⟨c,rfl⟩ := hs b
    exact DFunLike.congr_fun h c
  have he : coeff (obs redY y p - obs redY y p') (vel K) = lieDifferential redY y a := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro f
    dsimp only [p,p']
    rw [map_sub,coeff_apply,LinearMap.sub_apply,jet_value,jet_value,map_sub,vel_term,vel_term,
      map_zero,map_zero,sub_zero,sub_self]
  exact he ▸ hd.1 (vel K)

theorem tangent_criterion :
    Function.Surjective (birational red redY m.related m.isogeny) ↔
      vertical redY y π = minus π F w := by
  constructor
  · exact fun hs => le_antisymm (m.tangent_necessary hs) (vertical_lower m.estimates)
  intro ht
  let := ordinary_ft redY y
  refine all_fibers (birational_finite red redY m.related m.isogeny)
    m.ordinary_torsor.fppf (projection_finite red redY m.related m.isogeny)
    (projection_injective red redY m.related m.isogeny) ?_
  intro S _ _ p p' hp
  apply m.same_fiber.mpr
  rw [← ht]
  exact vertical_upper redY y (obs_kernel red redY m.related m.isogeny hp)

theorem normal_criterion :
    IsIntegrallyClosed (Coord x.property) ↔ IsIntegrallyClosed (Coord y.property) ∧
      vertical redY y π = minus π F w := by
  rw [m.normality,m.tangent_criterion]

end Mark

end PhaseTwo.ManuscriptOrbit.LieTranslation
