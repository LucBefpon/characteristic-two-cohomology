import PhaseTwo.ManuscriptPicardSectionRooted

/-!
# The action of the adjoint torus on ordinary points as a Laurent family
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open CharTwo.Symbol.RationalPath
open PhaseTwo.ManuscriptSpringer

def mobile (D : System d) : Subgroup (G.Point K) where
  carrier := {k | ∃ u : G.Point (Source D), ∀ t : TorusPoints K F.rank,
    Point.extend (SplitMap.eval K (entries D t)) u = F.T.τ t * k * (F.T.τ t)⁻¹}
  one_mem' := ⟨1,fun t => by rw [map_one,mul_one,mul_inv_cancel]⟩
  mul_mem' := by
    rintro k l ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*v,fun t => by rw [map_mul,hu,hv]; simp only [mul_assoc,inv_mul_cancel_left]⟩
  inv_mem' := by
    rintro k ⟨u,hu⟩
    exact ⟨u⁻¹,fun t => by rw [map_inv,hu,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]⟩

theorem mobile_torus (D : System d) : F.T.τ.range ≤ mobile D := by
  rintro _ ⟨b,rfl⟩
  refine ⟨base (Source D) (F.T.τ b),fun t => ?_⟩
  rw [extend_base,←map_mul,mul_comm,map_mul,mul_inv_cancel_right]
  rfl

theorem mobile_parameter [Infinite K] (D : System d) (ha : a ∈ effective D)
    (q : F.Parameter a) (b : K) : q.u b ∈ mobile D := by
  obtain ⟨v,hv⟩ := ha
  refine ⟨Point.extend (Polynomial.aeval ((v : Source D) * algebraMap K (Source D) b)) q.path,
    fun t => ?_⟩
  have he : SplitMap.eval K (entries D t) v = (character a t : K) :=
    congrArg Units.val (hv t)
  rw [root_apply,map_mul,he,AlgHom.commutes,Algebra.algebraMap_self_apply,q.scales]

structure Rotation (D : System d) where
  turn : G.Point K → G.Point (Source D)
  rule : ∀ k t, Point.extend (SplitMap.eval K (entries D t)) (turn k) =
    F.T.τ t * k * (F.T.τ t)⁻¹

theorem rotation [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] (g : Geometry d)
    (hc : Function.Bijective (restriction d)) (D : System d) : Nonempty (Rotation D) := by
  have h : ∀ k : G.Point K, ∃ u : G.Point (Source D), ∀ t : TorusPoints K F.rank,
      Point.extend (SplitMap.eval K (entries D t)) u = F.T.τ t * k * (F.T.τ t)⁻¹ :=
    Bruhat.generate g (mobile D) (mobile_torus D)
      (fun _ ha => mobile_parameter D (effective_root g hc D ha))
  choose u hu using h
  exact ⟨⟨u,hu⟩⟩

namespace Rotation
variable (r : Rotation D)

theorem at_one (k : G.Point K) : Point.extend (SplitMap.eval K (1 : TorusPoints K F.rank))
    (r.turn k) = k := by
  simpa only [entry_one,map_one,one_mul,inv_one,mul_one] using r.rule k 1

theorem cells [IsAlgClosed K] (z : Fin F.rank → K) (s : TorusPoints K F.rank) :
    Point.extend (SplitMap.eval K s) (r.turn (D.cells z)) =
      ((order F.rank).map (changed D z s)).prod * D.cells z := by
  obtain ⟨t,rfl⟩ := all_entries D s
  rw [r.rule]
  have h := shifted_product (u := []) (l := order F.rank) rfl D z (c := entries D t)
    (b := t) (fun i => (inv_inv _).symm)
  rw [System.word_nil,one_mul] at h
  exact h.symm

end Rotation

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
