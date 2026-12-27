import PhaseTwo.ManuscriptOrbitTranslationGroup
import CharTwo.VertexOrbitOpenTriangle
import CharTwo.VertexOrbitOpenRow

/-!
# The reduced orbit in the central translation test of Corollary 8.9

Use the open orbit functor of Proposition 8.7, embedded in the ambient
group via the actual orbit-closure quotient. A central translation in
the kernel changes no squared function. Thus it preserves the open
charts whenever it preserves the equations of the closure.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 45000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}

open CharTwo.PhaseTwo.AC CharTwo.Highest CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Toral _root_.PhaseTwo.DerivedCover
variable {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K}
open CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Span

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {redY : Y.Reductive} {y : Null Y} {t : Y.Point R}
variable [Algebra.FiniteType K C] {red : G.Reductive} {x : Null G}
open CharTwo.OrbitOpen

def OnOrbit (redY : Y.Reductive) (y : Null Y) (g : Y.Point R) : Prop :=
  ∃ p : ((groupAction redY y).lowerOpen (groupPoint redY y)).obj R,
    p.val.comp (groupProjection redY y) = g.eval

theorem OnOrbit.closure {g : Y.Point R} (h : OnOrbit redY y g) : OnClosure redY y g := by
  obtain ⟨p,hp⟩ := h
  intro a ha
  have hz : groupProjection redY y a = 0 := by
    apply (identify redY y).injective
    rw [identify_restrict,map_zero]
    exact Subtype.ext ha
  rw [← hp,AlgHom.comp_apply,hz,map_zero]

theorem OnClosure.present {g : Y.Point R} (h : OnClosure redY y g) :
    ∃ p : GroupCoord redY y →ₐ[K] R, p.comp (groupProjection redY y) = g.eval := by
  obtain ⟨q,rfl⟩ := OnClosure.iff.mp h
  refine ⟨q.comp (identify redY y).toAlgHom,AlgHom.ext fun a => ?_⟩
  change q (identify redY y (groupProjection redY y a)) = q ((fromOrbit redY y).rangeRestrict a)
  rw [identify_restrict]

theorem OnOrbit.conjugate (redY : Y.Reductive) (y : Null Y) (g : Y.Point R) :
    OnOrbit redY y (conjugated (expPoint redY y).val g) := by
  have hi : Function.Injective ((groupAction redY y).orbitAt (groupPoint redY y)) :=
    fun _ _ h => (group_normalization redY y).injective (Subtype.ext h)
  have h := orbit_cover _ _ redY hi
  refine ⟨⟨_,h.comp g.eval⟩,AlgHom.ext fun a => ?_⟩
  exact (congrArg g.eval (ordinary_restrict redY y a)).trans (fromOrbit_eval redY y g a)

theorem OnOrbit.mark (hc : IsConj (expPoint redY y).val n) :
    OnOrbit redY y (base R n) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp hc
  rw [base_mul,base_mul,base_inv]
  exact OnOrbit.conjugate redY y (base R g)

namespace Mark
variable (m : Mark red redY π x y F w)

include m

theorem translated_square (hk : π.point t = 1) {g : Y.Point R}
    (hg : OnClosure redY y g) (hh : OnClosure redY y (t*g)) (a : A) :
    (g.eval a)^2 = ((t*g).eval a)^2 := by
  have hc : Commute t g := (Subgroup.mem_center_iff.mp (m.isogeny.central R t hk) g).symm
  have ht := hh.square
  rw [hc.mul_pow,hg.square,mul_one] at ht
  obtain ⟨I,hs,_,hr⟩ := kernel_nil redY F m.isogeny hk ht
  have he : reduce I g = reduce I (t*g) := by rw [map_mul,hr,one_mul]
  have hr' := hs _ (reduce_eq.mp he a)
  rwa [AffineGroup.sub_sq K,sub_eq_zero] at hr'

theorem translate_orbit (hz : t ∈ minus π F w R) {g : Y.Point R} (hg : OnOrbit redY y g) :
    OnOrbit redY y (t*g) := by
  have hc := hg.closure
  have hh := m.translate hz hc
  obtain ⟨p,hp⟩ := hg
  obtain ⟨q,hq⟩ := hh.present
  refine ⟨⟨q,p.property.squares ?_⟩,hq⟩
  intro a
  obtain ⟨a,rfl⟩ := groupProjection_surj redY y a
  rw [← AlgHom.comp_apply,← AlgHom.comp_apply,hp,hq]
  exact m.translated_square hz.1 hc hh a

theorem orbit_iff (hz : t ∈ minus π F w R) (g : Y.Point R) :
    OnOrbit redY y (t*g) ↔ OnOrbit redY y g := by
  refine ⟨fun h => ?_,m.translate_orbit hz⟩
  have h' := m.translate_orbit ((minus π F w R).inv_mem hz) h
  rwa [inv_mul_cancel_left] at h'

theorem stabilizes_orbit (hk : π.point t = 1) :
    t ∈ minus π F w R ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (e : R →ₐ[K] S) (g : Y.Point S),
        OnOrbit redY y (Point.extend e t * g) ↔ OnOrbit redY y g := by
  constructor
  · intro h S _ _ e g
    exact m.orbit_iff (m.equations.extend e _ h) g
  intro h
  apply (m.stabilizes hk).mpr
  exact ((h R (AlgHom.id K R) _).mpr (OnOrbit.mark m.conjugate)).closure

theorem full_orbit (hker : ∀ v : Y.Point R,
    v ∈ SchemeCenter.points Y R → v^2 = 1 → π.point v = 1)
    (hc : t ∈ SchemeCenter.points Y R) :
    t ∈ minus π F w R ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (e : R →ₐ[K] S) (g : Y.Point S),
        OnOrbit redY y (Point.extend e t * g) ↔ OnOrbit redY y g := by
  refine ⟨fun h => (m.stabilizes_orbit h.1).mp h,fun h => ?_⟩
  apply (m.full_stabilizer hker hc).mpr
  exact ((h R (AlgHom.id K R) _).mpr (OnOrbit.mark m.conjugate)).closure

end Mark

end PhaseTwo.ManuscriptOrbit.Translation
