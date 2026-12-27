import PhaseTwo.ManuscriptOrbitLieGroup
import CharTwo.VertexOrbitOpenRow

/-!
# The Lie translation test on the open orbit functor

The squares of all functions on the upper closure are pulled back
from the lower cone. The translated point therefore belongs to the
same open locus, even on nonreduced test algebras. This proves the
stabilizer assertion in Corollary 8.9 directly on the open orbit.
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
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 40000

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

variable {u v' : Module.Dual K Y.lie →ₗ[K] R}

def OnOrbit (redY : Y.Reductive) (y : Null Y) (u : Module.Dual K Y.lie →ₗ[K] R) : Prop :=
  ∃ p : ((lieAct redY y).lowerOpen (atRep y.property)).obj R,
    values (p.val.comp (quotient y.property)) = u

theorem OnOrbit.mark (redY : Y.Reductive) (y : Null Y) (R : Type) [CommRing R] [Algebra K R] :
    OnOrbit redY y (obs redY y (atMark redY y R)) := by
  let i := (lieAct redY y).orbitAt (atRep y.property)
  have hi : Function.Injective i := (cone_model redY.smooth y.property).inj
  have hc := orbit_cover _ _ redY hi
  refine ⟨⟨_,hc.comp (1 : Y.Point R).eval⟩,congrArg values (AlgHom.ext fun b => ?_)⟩
  exact congrArg (1 : Y.Point R).eval (pulled_lie redY y b)

theorem OnOrbit.present :
    OnOrbit redY y u ↔
      ∃ p : ordinary redY y →ₐ[K] R, obs redY y p = u ∧
        OrbitOpen.Covers (p.comp (identify redY y).toAlgHom)
          (charts ((lieAct redY y).orbitAt (atRep y.property))) := by
  have he (p : ordinary redY y →ₐ[K] R) :
      obs redY y p = values ((p.comp (identify redY y).toAlgHom).comp (quotient y.property)) := by
    refine congrArg values (AlgHom.ext fun b => ?_)
    change p ((pull redY y).rangeRestrict b) = p (identify redY y (quotient y.property b))
    rw [identify_restrict]
  constructor
  · rintro ⟨p,rfl⟩
    let q := p.val.comp (identify redY y).symm.toAlgHom
    have hq : q.comp (identify redY y).toAlgHom = p.val := by
      apply AlgHom.ext
      intro a
      exact congrArg p.val ((identify redY y).symm_apply_apply a)
    exact ⟨q,by rw [he,hq],by rw [hq]; exact p.property⟩
  rintro ⟨q,rfl,hq⟩
  exact ⟨⟨_,hq⟩,(he q).symm⟩

theorem OnOrbit.closure (h : OnOrbit redY y u) : OnClosure redY y u :=
  let ⟨p,hp,_⟩ := OnOrbit.present.mp h
  ⟨p,hp⟩

namespace Mark
variable (m : Mark red redY π x y F w)

include m

theorem translate_open (hu : first (minus π F w) u) (hv : OnOrbit redY y v') :
    OnOrbit redY y (v' + u) := by
  obtain ⟨p,rfl,hp⟩ := OnOrbit.present.mp hv
  obtain ⟨q,hq⟩ := m.translate hu (show OnClosure redY y (obs redY y p) from ⟨_,rfl⟩)
  have he : q.comp (projection red redY m.related) = p.comp (projection red redY m.related) := by
    apply obs_ext
    apply LinearMap.ext
    intro f
    rw [projected_obs,projected_obs,hq,LinearMap.add_apply,(first_kernel hu).1 f,add_zero]
  have hr : (q.comp (pull redY y).rangeRestrict).comp π.pullN =
      (p.comp (pull redY y).rangeRestrict).comp π.pullN := by
    rw [← projected_point red redY m.related,← projected_point red redY m.related,he]
  refine OnOrbit.present.mpr ⟨q,hq,square_cover hp ?_⟩
  intro a
  obtain ⟨b,rfl⟩ := quotient_surjective y.property a
  obtain ⟨c,hc⟩ := ManuscriptLate.ConeDescent.squares redY m.isogeny b
  change π.pullN c = b^2 at hc
  have h := DFunLike.congr_fun hr c
  simp only [AlgHom.comp_apply,hc,map_pow] at h
  simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,identify_restrict]
  exact h.symm

theorem open_iff (hu : first (minus π F w) u) (v : Module.Dual K Y.lie →ₗ[K] R) :
    OnOrbit redY y (v + u) ↔ OnOrbit redY y v := by
  have hh : u + u = 0 := LinearMap.ext fun f => CharTwo.twice K (u f)
  refine ⟨fun h => ?_,m.translate_open hu⟩
  have h' := m.translate_open hu h
  rwa [add_assoc,hh,add_zero] at h'

theorem stabilizes_open (hk : VerticalPoint π u) :
    first (minus π F w) u ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (e : R →ₐ[K] S)
        (v : Module.Dual K Y.lie →ₗ[K] S),
        OnOrbit redY y (v + e.toLinearMap.comp u) ↔ OnOrbit redY y v := by
  constructor
  · intro hu S _ _ e v
    exact m.open_iff (first_map hu e) v
  intro h
  apply (m.stabilizes hk).mpr
  exact ((h R (AlgHom.id K R) _).mpr (OnOrbit.mark redY y R)).closure

theorem full_open (hk : KillsCenterTwo π) (hc : ∀ l, coeff u l ∈ adCenter Y) :
    first (minus π F w) u ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (e : R →ₐ[K] S)
        (v : Module.Dual K Y.lie →ₗ[K] S),
        OnOrbit redY y (v + e.toLinearMap.comp u) ↔ OnOrbit redY y v :=
  m.stabilizes_open (hk.vertical redY m.data hc)

end Mark

end PhaseTwo.ManuscriptOrbit.LieTranslation
