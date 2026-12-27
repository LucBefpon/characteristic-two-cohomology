import PhaseTwo.ManuscriptPicardSectionDimension
import PhaseTwo.ManuscriptSteinbergIdeal

/-! # Density of the Steinberg-section orbit on the unipotent fibre -/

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

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]
    [IsDomain (Coord p G)]

theorem dominates (g : Geometry d) (q : Lines D) (z : Fin F.rank → K)
    (m : Coord p G →ₐ[K] A) (hm : point m =
      G.generic * base A (D.cells z) * G.generic⁻¹)
    (hd : (F.rank : WithBot ℕ∞) + ringKrullDim (Coord p G) ≤ Module.finrank K G.lie) :
    Function.Injective m := by
  let R := m.range
  let b : Coord p G →ₐ[K] R := m.rangeRestrict
  have hs : Function.Surjective b := m.rangeRestrict_surjective
  let := Algebra.FiniteType.of_surjective b hs
  let w : G.Point R := point b
  have he : Point.extend m.range.val w = G.generic * base A (D.cells z) * G.generic⁻¹ := hm
  have h : ∀ y : G.Point K, ∃ e : R →ₐ[K] K, Point.extend e w = y * D.cells z * y⁻¹ := by
    intro y
    refine ⟨y.eval.comp m.range.val,?_⟩
    rw [← Point.extend_extend,he,map_mul,map_mul,map_inv,extend_base,extend_generic]
    rfl
  have hp := hd.trans (dimension g q z w h)
  obtain ⟨a,ha⟩ := Local.affine_dim K (Coord p G)
  obtain ⟨c,hc⟩ := Local.affine_dim K R
  have hq : Function.Injective b := by
    by_contra hn
    have hl := Branch.dim_drop (f := b) hs hn
    rw [ha,hc,← Nat.cast_add,← Nat.cast_add] at hp
    rw [ha,hc] at hl
    exact (Nat.cast_lt.mp hl).not_ge (Nat.le_of_add_le_add_left (Nat.cast_le.mp hp))
  exact fun _ _ h => hq (Subtype.ext h)

theorem density (g : Geometry d) (hr : d.RootRank) (D : System d) (z : Fin F.rank → K)
    (hz : Power p (D.cells z))
    (hd : (F.rank : WithBot ℕ∞) + ringKrullDim (Coord p G) ≤ Module.finrank K G.lie) :
    Incidence.Dense p (D.cells z) := by
  obtain ⟨q⟩ := lines g hr D
  let h := ((hz.extend (Algebra.ofId K A)).conjugate G.generic).on
  have hi := dominates g q z (toPoint h) (point_toPoint h) hd
  intro Z hZ hh y hy
  by_contra hn
  obtain ⟨f,hf,hfy,hfz⟩ := hZ _ hn
  obtain ⟨a,ha⟩ := hf.represent
  have h₀ : restrict p G a = 0 := by
    apply hi
    rw [map_zero,← point_eval,point_toPoint]
    apply CharTwo.Projective.test_zero K
    intro b
    let k : G.Point K := ⟨b⟩
    rw [← Point.extend_eval]
    rw [map_mul,map_mul,map_inv,extend_generic]
    have he : Point.extend k.eval (Point.extend (Algebra.ofId K A) (D.cells z)) = D.cells z :=
      Point.ext (AlgHom.ext fun _ => k.eval.commutes _)
    rw [he]
    exact (ha _).symm.trans (hfz _ (hh _))
  exact hfy ((ha _).trans ((show a ∈ ideal p G from Ideal.Quotient.eq_zero_iff_mem.mp h₀) K y hy))

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
