import PhaseTwo.ManuscriptPicardSectionPatch
import PhaseTwo.ManuscriptSpringerDimension

/-! # The Steinberg-section orbit has codimension at most the rank -/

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

open CharTwo.Symbol.RationalPath
open PhaseTwo.ManuscriptSpringer

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

omit [IsDomain A] in
theorem covers (g : Geometry d) (q : Lines D) (z : Fin F.rank → K) (v : G.lie) :
    ∃ y : K → G.Point K, HasVelocity y v ∧ ∀ t, ∃ (k : G.Point K) (c : Fin F.rank → K),
      y t = k * D.cells z * k⁻¹ * (D.cells z)⁻¹ * ManuscriptSpringer.atPoint (patch q z) c := by
  obtain ⟨⟨x,s,r⟩,rfl⟩ := full g q z v
  obtain ⟨y,hy⟩ := path g x
  have hh := ((hy.mul (twist_sum D z s)).mul ((inverse hy).conj (D.cells z))).mul
    (flank_sum q z r)
  rw [sweep_apply,show x - localAd (D.cells z) x + ∑ i, s i • twist D z i =
      x + (∑ i, s i • twist D z i) + localAd (D.cells z) (-x) by rw [map_neg];abel]
  refine ⟨_,hh,fun t => ?_⟩
  obtain ⟨b,hb⟩ := realize D z (fun i => unitLine 1 (s i*t))
  refine ⟨y t * F.T.τ b,fun i => r i*t,?_⟩
  rw [hb]
  group

theorem detects (g : Geometry d) (q : Lines D) (z : Fin F.rank → K) (a : A)
    (ha : ∀ (k : G.Point K) (c : Fin F.rank → K),
      (k * D.cells z * k⁻¹ * (D.cells z)⁻¹ * ManuscriptSpringer.atPoint (patch q z) c).eval a = 0) :
    a = 0 := by
  let S := {y : G.Point K | ∃ (k : G.Point K) (c : Fin F.rank → K),
    y = k * D.cells z * k⁻¹ * (D.cells z)⁻¹ * ManuscriptSpringer.atPoint (patch q z) c}
  apply PhaseTwo.Manuscript.Forms.dense (S := S) (covers g q z)
  rintro _ ⟨k,c,rfl⟩
  exact ha _ _

omit [IsDomain A] in
theorem group_lower (hs : G.Smooth) : (Module.finrank K G.lie : WithBot ℕ∞) ≤ ringKrullDim A := by
  let := G.nontrivial_ring
  obtain ⟨m,hm⟩ := Local.affine_dim K A
  obtain ⟨s,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K A)
  obtain ⟨ht,hg⟩ := Depth.group_equations hq G hs
  rw [hm]
  apply Nat.cast_le.mpr
  by_contra! hn
  apply not_excess q hq hg
  rw [hm,← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
