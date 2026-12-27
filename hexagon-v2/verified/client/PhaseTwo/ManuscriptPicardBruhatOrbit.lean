import PhaseTwo.ManuscriptPicardBruhatStandard
import PhaseTwo.ManuscriptPicardSectionClass
import PhaseTwo.ManuscriptSteinbergUnipotent

/-!
# A dense conjugacy class contains a principal open in the geometric unipotent variety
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

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] {p : ℕ}
    [Fact p.Prime] [CharP K p]

theorem dense_injective (hx : Power p x) (hd : Incidence.Dense p x) :
    Function.Injective (toPoint (((hx.extend (Algebra.ofId K A)).conjugate G.generic).on)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) a
  rw [toPoint_eval] at ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Incidence.ideal_of_closed_points (L := K) (hd _ (level b 0) ?_)
  intro g
  have he : Point.extend g.eval (Point.extend (Algebra.ofId K A) x) = x :=
    Point.ext (AlgHom.ext fun _ => g.eval.commutes _)
  have hh := congrArg g.eval ha
  rw [←Point.extend_eval,map_mul,map_mul,map_inv,extend_generic,he,map_zero] at hh
  exact hh

theorem dense_open [IsDomain (Coord p G)] (hx : Power p x) (hd : Incidence.Dense p x) :
    ∃ a : A, (∃ y : G.Point K, Power p y ∧ y.eval a ≠ 0) ∧
      ∀ y : G.Point K, Power p y → y.eval a ≠ 0 → ∃ g : G.Point K, y = g*x*g⁻¹ := by
  obtain ⟨b,hb,hh⟩ := SplitOpen.image _ (dense_injective hx hd)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) b
  refine ⟨a,?_,?_⟩
  · by_contra! hn
    exact hb (Ideal.Quotient.eq_zero_iff_mem.mpr (Incidence.ideal_of_closed_points (L := K) hn))
  intro y hy h
  obtain ⟨f,hf⟩ := hh (toPoint hy.on) (by rw [toPoint_eval];exact h)
  let g : G.Point K := ⟨f⟩
  have he : Point.extend f (Point.extend (Algebra.ofId K A) x) = x :=
    Point.ext (AlgHom.ext fun _ => f.commutes _)
  have h' := congrArg point hf
  rw [point_comp,point_toPoint,point_toPoint,map_mul,map_mul,map_inv,extend_generic,he] at h'
  exact ⟨g,h'.symm⟩

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
