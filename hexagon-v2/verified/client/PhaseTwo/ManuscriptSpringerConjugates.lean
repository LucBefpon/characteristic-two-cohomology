import PhaseTwo.ManuscriptSpringerTorus

/-!
# Regular conjugation parameters in the upper unipotent radical
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

namespace OppositeCharts
variable [IsAlgClosed K] (c : OppositeCharts d) (g : Geometry d) {i : d.roots}

open Coweights

def rotateUpper (x : G.Point K) : Patch G (↥d.roots) :=
  c.right.patch * base _ x * c.right.patch⁻¹

theorem rotate_at (x : G.Point K) (t : d.roots → K) :
    atPoint (c.rotateUpper x) t =
      atPoint c.right.patch t * x * (atPoint c.right.patch t)⁻¹ := by
  rw [atPoint,rotateUpper,map_mul,map_mul,map_inv,extend_base]
  rfl

include g in
theorem fixed_simple {x : G.Point K} (hx : x ∈ F.T.rising d.twiceRho)
    (hi : i.val ∈ simpleRoots d.roots) :
    (c.rotateUpper x).eval (c.right.coord i) = MvPolynomial.C (x.eval (c.right.coord i)) := by
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply (Vertex.vanishes_iff_radical K ⊥ _).mp
  intro y _
  rw [MvPolynomial.aeval_unique y,map_sub,MvPolynomial.aeval_C,
    ←patch_eval,c.rotate_at,c.right.conjugation (c.up_min g) (c.up_simple g hi)
      (c.right.word.mem _) hx,Algebra.algebraMap_self_apply,sub_self]

def orbitPolynomial (x : G.Point K) (m : Coweights d) (i : d.roots) :
    MvPolynomial (Index d) K :=
  m.scale i * MvPolynomial.rename Sum.inl ((c.rotateUpper x).eval (c.right.coord i))

include g in
theorem orbit_coordinate (m : Coweights d) {x : G.Point K} (hx : x ∈ F.T.rising d.twiceRho)
    (hi : i.val ∈ simpleRoots d.roots) :
    c.orbitPolynomial x m i = MvPolynomial.C (x.eval (c.right.coord i)) *
      MvPolynomial.X (.inr (⟨i.val,hi⟩ : CharTwo.PhaseTwo.AC.Node d))^m.n := by
  rw [orbitPolynomial,m.simple i hi,c.fixed_simple g hx hi,MvPolynomial.rename_C,mul_comm]

include g in
theorem formula (m : Coweights d) (x : G.Point K) (i : d.roots) (t : Index d → K)
    (z : CharTwo.PhaseTwo.AC.Node d → Kˣ) (hz : ∀ j, t (.inr j) = (z j : K)) :
    MvPolynomial.aeval t (c.orbitPolynomial x m i) =
      (character i.val (m.torus z) : K) *
        (atPoint (c.rotateUpper x) (t ∘ Sum.inl)).eval (c.right.coord i) := by
  rw [orbitPolynomial,map_mul,m.scale_apply g _ t z hz,←at_rename (c.rotateUpper x),
    patch_eval,Point.extend_eval]

end OppositeCharts

end
end PhaseTwo.ManuscriptSpringer
