import PhaseTwo.ManuscriptPicardSectionTwist
import PhaseTwo.ManuscriptSpringerCells

/-! # A transverse polynomial patch and density of its product with the orbit -/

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
open PhaseTwo.Manuscript.Forms.Parameter

variable [Infinite K]

open PhaseTwo.ManuscriptSpringer

omit [Infinite K] in
theorem product_velocity {r : ℕ} {v : Fin r → G.lie} {y : K → Fin r → G.Point K}
    (h : ∀ i, HasVelocity (fun t => y t i) (v i)) :
    HasVelocity (fun t => ((order r).map (y t)).prod) (∑ i,v i) := by
  have main (l : List (Fin r)) (hl : l.Nodup) :
      HasVelocity (fun t => (l.map (y t)).prod) (∑ i ∈ l.toFinset,v i) := by
    induction l with
    | nil =>
      simp only [List.map_nil,List.prod_nil,List.toFinset_nil,Finset.sum_empty]
      exact HasVelocity.one G
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi)]
      exact (h i).mul (ih hl)
  simpa only [show (order r).toFinset = Finset.univ by ext;simp [order]] using
    main (order r) (List.nodup_finRange _)

theorem twist_sum (D : System d) (z s : Fin F.rank → K) :
    HasVelocity (fun t => ((order F.rank).map
      (changed D z (fun i => unitLine 1 (s i*t)))).prod) (∑ i, s i • twist D z i) :=
  product_velocity (y := fun t => changed D z (fun i => unitLine 1 (s i*t)))
    (v := fun i => s i • twist D z i) (fun i => motion_velocity D z i _)

def segment (q : Lines D) (z : Fin F.rank → K) (i : Fin F.rank) : Patch G (Fin F.rank) :=
  let g := base (MvPolynomial (Fin F.rank) K) (D.word (before i) z)
  g * Point.extend (Polynomial.aeval (MvPolynomial.X i)) (q.root i).path * g⁻¹

theorem segment_apply (q : Lines D) (z y : Fin F.rank → K) (i : Fin F.rank) :
    ManuscriptSpringer.atPoint (segment q z i) y = D.word (before i) z * (q.root i).u (y i) *
      (D.word (before i) z)⁻¹ := by
  let t := MvPolynomial.aeval (R := K) y
  have he : Point.extend t (Point.extend (Polynomial.aeval (MvPolynomial.X i))
      (q.root i).path) = (q.root i).u (y i) := by
    rw [← (q.root i).path_at]
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [Point.specializeAt_eval,Point.extend_eval,Point.extend_eval,
      ← Polynomial.aeval_algHom_apply,Polynomial.coe_aeval_eq_eval]
    rw [show t = _ from rfl,MvPolynomial.aeval_X]
  simp only [ManuscriptSpringer.atPoint,segment,map_mul,map_inv,extend_base]
  rw [show Point.extend (MvPolynomial.aeval y) _ = _ from he]
  rfl

def patch (q : Lines D) (z : Fin F.rank → K) : Patch G (Fin F.rank) :=
  ((order F.rank).map (segment q z)).prod

theorem flank_sum (q : Lines D) (z s : Fin F.rank → K) :
    HasVelocity (fun t => ManuscriptSpringer.atPoint (patch q z) (fun i => s i*t)) (∑ i,s i • flank q z i) := by
  simp only [ManuscriptSpringer.atPoint,patch,map_list_prod,List.map_map]
  apply product_velocity (v := fun i => s i • flank q z i)
    (y := fun t => Point.extend (MvPolynomial.aeval (fun i => s i*t)) ∘ segment q z)
  intro i
  change HasVelocity (fun t => ManuscriptSpringer.atPoint (segment q z i) (fun j => s j*t)) _
  simp only [segment_apply,flank,←map_smul]
  exact (velocity (q.root i) _).conj _

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
