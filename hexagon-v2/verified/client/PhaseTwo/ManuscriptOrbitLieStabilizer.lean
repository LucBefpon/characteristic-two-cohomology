import PhaseTwo.ManuscriptOrbitLieOrbitLift

/-!
# Central translation stabilizers in the Lie orbit

At the marked point the fiber of projection is already the translation
group, even before normalization. Lift through the homogeneous-space
chart after faithfully flat base change and descend the resulting
linear and square equations.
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

variable {u v' : Module.Dual K Y.lie →ₗ[K] R} {V : Submodule K Y.lie}

def OnClosure (redY : Y.Reductive) (y : Null Y)
    (u : Module.Dual K Y.lie →ₗ[K] R) : Prop :=
  ∃ p : ordinary redY y →ₐ[K] R, obs redY y p = u

def VerticalPoint (π : Y.Hom G) (u : Module.Dual K Y.lie →ₗ[K] R) : Prop :=
  ∀ f : Module.Dual K G.lie, u (f.comp π.tangent) = 0

omit [IsAlgClosed K] in
theorem first_map (hu : first V u) (e : R →ₐ[K] S) : first V (e.toLinearMap.comp u) := by
  rw [first_equations] at hu ⊢
  exact ⟨fun b hb => by change e (u b) = 0; rw [hu.1 _ hb,map_zero],
    fun b => by change e (u b) ^ 2 = 0; rw [← map_pow,hu.2,map_zero]⟩

omit [IsAlgClosed K] in
theorem first_of_map {e : R →ₐ[K] S} (he : Function.Injective e)
    (hu : first V (e.toLinearMap.comp u)) : first V u := by
  rw [first_equations] at hu ⊢
  exact ⟨fun b hb => he (by rw [map_zero]; exact hu.1 b hb),
    fun b => he (by rw [map_zero,map_pow]; exact hu.2 b)⟩

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K C] [IsAlgClosed K] in
theorem kernel_map (hu : KernelOne π u) (e : R →ₐ[K] S) :
    KernelOne π (e.toLinearMap.comp u) :=
  ⟨fun b => by change e (u _) = 0; rw [hu.1,map_zero],
    fun b => by change e (u b) ^ 2 = 0; rw [← map_pow,hu.2,map_zero]⟩

omit [IsAlgClosed K] in
theorem map_mark (e : R →ₐ[K] S) (redY : Y.Reductive) (y : Null Y) :
    e.comp ((atMark redY y R).comp (pull redY y).rangeRestrict) =
      pos redY y (1 : Y.Point S) := by
  change e.comp (pos redY y (1 : Y.Point R)) = _
  rw [pos_one,pos_one]
  exact AlgHom.ext fun b => e.commutes _

namespace Mark
variable (m : Mark red redY π x y F w)

include m

theorem translate (hu : first (minus π F w) u) (hv : OnClosure redY y v') :
    OnClosure redY y (v' + u) := by
  obtain ⟨p,rfl⟩ := hv
  obtain ⟨p',h,_⟩ := m.ordinary_torsor.translate p _ hu
  exact ⟨p',h.1⟩

theorem stabilizes (hk : VerticalPoint π u) :
    first (minus π F w) u ↔ OnClosure redY y (obs redY y (atMark redY y R) + u) := by
  refine ⟨fun hu => m.translate hu ⟨_,rfl⟩,?_⟩
  rintro ⟨p,hp⟩
  have h : p.comp (projection red redY m.related) =
      (atMark redY y R).comp (projection red redY m.related) := by
    apply obs_ext
    apply LinearMap.ext
    intro f
    rw [projected_obs,projected_obs,hp,LinearMap.add_apply,hk f,add_zero]
  have hu := obs_kernel red redY m.related m.isogeny h
  have hd := sub_eq_iff_eq_add'.mpr hp
  rw [hd] at hu
  obtain ⟨S,_,_,e,g,he,hg⟩ := lift_mark red redY m.isogeny m.related p h
  have h' : diff redY y g = e.toLinearMap.comp u := by
    apply LinearMap.ext
    intro b
    rw [diff,LinearMap.sub_apply,← hg,← map_mark e redY y,values_map e,values_map e,← map_sub]
    exact congrArg e (LinearMap.congr_fun hd b)
  have h₀ := kernel_map hu e
  rw [← h'] at h₀
  have h₁ := m.estimates.upper _ h₀
  rw [h'] at h₁
  exact first_of_map he h₁

theorem stabilizes_closure (hk : VerticalPoint π u) :
    first (minus π F w) u ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (e : R →ₐ[K] S)
        (v : Module.Dual K Y.lie →ₗ[K] S),
        OnClosure redY y v → OnClosure redY y (v + e.toLinearMap.comp u) := by
  constructor
  · intro hu S _ _ e _ hv
    exact m.translate (first_map hu e) hv
  intro h
  exact (m.stabilizes hk).mpr (h R (AlgHom.id K R) _ ⟨atMark redY y R,rfl⟩)

theorem stabilizes_orbit (hk : VerticalPoint π u) :
    first (minus π F w) u ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (e : R →ₐ[K] S) (h : Y.Point S),
        ∃ g : Y.Point S, values (pos redY y g) = values (pos redY y h) + e.toLinearMap.comp u := by
  constructor
  · intro hu S _ _ e h
    obtain ⟨q⟩ := frame_exists m.estimates.lower
    obtain ⟨g,hg,_⟩ := q.realize redY m.isogeny (first_map hu e)
    have h₀ := first_kernel (first_map hu e)
    rw [← hg] at h₀
    exact ⟨h*g,sub_eq_iff_eq_add'.mp ((central_add m.isogeny h₀ h).trans hg)⟩
  intro h
  obtain ⟨g,hg⟩ := h R (AlgHom.id K R) 1
  exact (m.stabilizes hk).mpr ⟨g.eval.comp (ordinary redY y).val,hg⟩

end Mark

end PhaseTwo.ManuscriptOrbit.LieTranslation
