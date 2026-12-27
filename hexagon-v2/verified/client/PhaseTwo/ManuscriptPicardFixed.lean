import PhaseTwo.ManuscriptPicardTransformation
import PhaseTwo.ManuscriptOrbitCharacterTest
import PhaseTwo.RepStationary

/-!
# Invariance under the ordinary stabilizer upstairs

The character test handles the reduced centralizer. Dual-number torus
points test all remaining infinitesimal directions of the stabilizer.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

open CharTwo.AffineGroup.OrbitRank CharTwo.AffineGroup.Cartier Module
open _root_.PhaseTwo.OrbitFieldGradedLocal

namespace Toral
open _root_.PhaseTwo.ManuscriptPicard.Label
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.DefectGood _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem character_trivial (hn : F.Implements n w.toLinearMap)
    (t : Fin F.rank → Bˣ) (ht : Commute (F.T.splitMap.hom B t) (base B n)) (ρ : F.P) :
    ringCharacter (ρ - w ρ) t = 1 := by
  have he : torusActRing w.toLinearMap t = t := by
    apply F.T.splitMap_closed.1 B
    rw [← ManuscriptOrbit.normalizer_on_rings hn, mul_assoc,ht.eq,inv_mul_cancel_left]
  rw [ringCharacter_sub,← show ringCharacter ρ (torusActRing w.toLinearMap t) =
    ringCharacter (w ρ) t from ringCharacter_torusActRing _ _ _,he,mul_inv_cancel]

variable (m : Mark red redY π x y F w)
    (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (ho : OpenAt F (expPoint redY y).val)
    {ρ : F.P} (hρ : (2 : ℤ) • ρ = ∑ b ∈ m.data.roots, b) {q : m.data.RootGroups}

include m in
theorem stabilizes (h : Y.Point B) (he : Commute h (base B (expPoint redY y).val)) :
    Stabilizes red x π h := by
  have hh := congrArg π.point he.eq
  rw [map_mul,map_mul,point_base,m.related] at hh
  exact hh

include hn ho hρ

theorem torus_fix (q : m.data.RootGroups) (h : Y.Point B)
    (hh : h ∈ (F.T.splitMap.hom B).range) (he : Commute h (base B (expPoint redY y).val))
    (g : Y.Point K) (s : Index m → orbit_normal red x) :
    (base B g * h).eval (volume (fields m q) s) =
      algebraMap K B (g.eval (volume (fields m q) s)) := by
  obtain ⟨t,rfl⟩ := hh
  rw [transform m q hn ho hρ t (stabilizes m _ he),character_trivial hn t he,Units.val_one,one_mul]

theorem fixed_points (hq : q.RootSpaces) (s : Index m → orbit_normal red x) :
    RightFixed (expPoint redY y).val (volume (fields m q) s) := by
  let := orbit_normal_finite red x
  let sep := Y.separating_of_smooth redY.smooth
  obtain ⟨r,hr⟩ := volume_unit (independent m hn ho hq)
  intro h hh
  have hh' : h ∈ Subgroup.centralizer ({(expPoint redY y).val} : Set (Y.Point K)) :=
    Rep.fixed_iff.mpr (by rw [(invol_iff _).mp (expPoint redY y).property]; exact hh)
  refine fixed_char sep (determinant m hn ho hq)
    (volume_moves (laws m q) (stable red π x)) (fun t ht => ?_)
    (ManuscriptOrbit.character_test redY m.data hn (expPoint redY y).property ho)
    hr (fun t ht => ?_) s h hh'
  · apply AlgHom.ext
    intro a
    have hc := fixed_under m t (stabilizes m t (Subgroup.mem_centralizer_singleton_iff.mp ht)) a 1
    rw [one_mul] at hc
    exact hc
  obtain ⟨u,hu⟩ := ht.1
  have ht' : t ∈ (F.T.splitMap.hom K).range := ⟨u,by rw [F.T.splitMap_ground,hu]⟩
  have he := torus_fix m hn ho hρ q t ht' (Subgroup.mem_centralizer_singleton_iff.mp ht.2) 1 r
  rwa [base_one,one_mul,Point.one_eval,Algebra.algebraMap_self_apply,
    Algebra.algebraMap_self_apply,hr] at he

theorem fixed_tangent (q : m.data.RootGroups) (s : Index m → orbit_normal red x)
    (v : toralFixed F (expPoint redY y).val) :
    Cartier.field Y v.val (volume (fields m q) s) = 0 := by
  have ht' (u : Y.lie) : u ∈ subgroupLie F.T.τ.range ↔
      step u ∈ (F.T.splitMap.hom (Trunc K 2)).range := by
    rw [← ManuscriptOrbit.tangent_closed,step_subgroup,Torus.splitMap_range]
    rfl
  have ht := (ht' v.val).mp v.property.1
  have he : Commute (step v.val) (base (Trunc K 2) (expPoint redY y).val) := by
    have hl := step_ad (expPoint redY y).val v.val
    rw [v.property.2] at hl
    exact (eq_mul_inv_iff_mul_eq.mp hl)
  let sep := Y.separating_of_smooth redY.smooth
  apply sep
  intro g
  have hu := torus_fix m hn ho hρ q _ ht he g s
  have hv := left_eval g⁻¹ (step v.val) (volume (fields m q) s)
  rw [base_inv,inv_inv,hu] at hv
  rw [← Y.regular_apply,Cartier.value sep,Y.regularL_apply,← dual_slope,map_zero]
  exact (congrArg (vel K) hv).trans (scalar_vel _)

theorem ordinary (hq : q.RootSpaces) (s : Index m → orbit_normal red x) :
    volume (fields m q) s ∈ orbit_normal redY y :=
  stationary_of_toral redY m.data y hn
    (open_omega_empty redY m.data (expPoint redY y).property hn ho)
    (fixed_points m hn ho hρ hq s) (fixed_tangent m hn ho hρ q s)

end Toral
end PhaseTwo.ManuscriptPicard
