import PhaseTwo.ManuscriptSpringerBig
import CharTwo.SymbolIndexRoots

/-!
# Transport of contracting subgroups and signs along the normalizer
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace Bruhat

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    {η θ : F.Y} {x y n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {i : d.roots}

theorem move_line (hn : F.Implements n w.toLinearMap) (η : F.Y) (t : Kˣ) :
    n⁻¹ * F.T.τ (cocharacter η t) * n =
      F.T.τ (cocharacter (Lattice.dualMap w.toLinearMap η) t) := by
  obtain ⟨u,hu,he⟩ := hn (cocharacter η t)
  rw [hu]
  apply congrArg F.T.τ
  apply character_separates_points
  intro a
  rw [←he,character_pair,character_pair,dual_pair]

theorem move_rising (hn : F.Implements n w.toLinearMap) (hx : x ∈ F.T.rising η) :
    n⁻¹*x*n ∈ F.T.rising (Lattice.dualMap w.toLinearMap η) := by
  intro a
  obtain ⟨f,hf,he⟩ := to_limit hx ((conjugate n).pull a)
  refine ⟨f,?_,fun t => ?_⟩
  · rw [hf,← Hom.point_eval, map_one, Point.one_eval,Algebra.algebraMap_self_apply]
  rw [he,← Hom.point_eval,conjugate_at,F.T.flow_eq,← move_line hn]
  simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

theorem moved_signed (g : Geometry d) (hn : F.Implements n w.toLinearMap)
    (ha : a ∈ d.signedRoots) : w a ∈ d.signedRoots := by
  obtain ⟨hz,v,hv,hw⟩ := g.support.signed_iff.mp ha
  exact g.support.signed_iff.mpr ⟨w.map_ne_zero_iff.mpr hz,_,
    (localAdEquiv n).map_ne_zero_iff.mpr hv,hn.adjoint hw⟩

variable [IsAlgClosed K]

theorem moved_positive (g : Geometry d) (hn : F.Implements n w.toLinearMap)
    (hp : ∀ a ∈ simpleRoots d.roots, w a ∈ d.roots) (ha : a ∈ d.roots) :
    w a ∈ d.roots := by
  have h : 0 ≤ d.height (w a) := by
    let S : AddSubmonoid F.P := {
      carrier := {a | 0 ≤ d.height (w a)}
      zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero,d.height_zero,le_refl]
      add_mem' := fun {x y} hx hy => by
        change 0 ≤ d.height (w (x+y))
        rw [map_add,d.height_add]
        exact add_nonneg hx hy }
    have hs : AddSubmonoid.closure (d.roots : Set F.P) ≤ S := by
      rw [g.support.positive.simple_closure (Finset.Subset.refl _)]
      exact AddSubmonoid.closure_le.mpr fun a ha => (g.support.positive _ (hp a ha)).le
    exact hs (AddSubmonoid.subset_closure ha)
  refine ((d.mem_signedRoots _).mp (moved_signed g hn (g.positive ha))).resolve_right ?_
  intro h'
  have hm := g.support.positive _ h'
  rw [height,neg_pair] at hm
  rw [height] at h
  omega

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
