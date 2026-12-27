import PhaseTwo.ManuscriptSpringerBig
import CharTwo.LocalCascadeTorus

/-!
# Independent simple coordinates via integral multiples of the fundamental coweights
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

open CharTwo.PhaseTwo.AC
variable [IsAlgClosed K]

structure Coweights (d : F.Data) where
  rays : Node d → F.Y
  n : ℕ
  positive : 0 < n
  dual : ∀ i j : Node d, Lattice.pair i.val (rays j) = if i = j then (n : ℤ) else 0

theorem coweights (g : Geometry d) : Nonempty (Coweights d) := by
  let M := cartanMatrix d
  have h : 0 < M.det^2 := sq_pos_of_ne_zero (det_ne_zero g.support)
  let u (j : Node d) := M.cramer (M.det • Pi.single j 1)
  refine ⟨⟨fun j => coSum d (u j),(M.det^2).toNat,by omega,fun i j => ?_⟩⟩
  have he : M.mulVec (u j) = M.det^2 • Pi.single j 1 := by
    rw [show u j = _ from rfl,Matrix.mulVec_cramer,smul_smul,pow_two]
  rw [pair_coSum,Int.toNat_of_nonneg h.le]
  calc
    _ = M.mulVec (u j) i := Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = _ := by rw [he,Pi.smul_apply,smul_eq_mul,Pi.single_apply]; split <;> simp

omit [IsAlgClosed K] in
theorem of_nodes (h : d.PositiveHeights) (S : AddSubmonoid F.P)
    (hs : ∀ i : Node d, i.val ∈ S) (i : d.roots) : i.val ∈ S := by
  have ht : AddSubmonoid.closure (d.roots : Set F.P) ≤ S := by
    rw [h.simple_closure (Finset.Subset.refl _)]
    exact AddSubmonoid.closure_le.mpr fun a ha => hs ⟨a,ha⟩
  exact ht (AddSubmonoid.subset_closure i.property)

namespace Coweights
variable (c : Coweights d)

theorem nonnegative (g : Geometry d) (i : d.roots) (j : Node d) :
    0 ≤ Lattice.pair i.val (c.rays j) := by
  let S : AddSubmonoid F.P := {
    carrier := {x | 0 ≤ Lattice.pair x (c.rays j)}
    zero_mem' := (zero_pair _).ge
    add_mem' := fun {x y} hx hy => (add_nonneg hx hy).trans (add_pair x y _).ge }
  apply of_nodes g.support.positive S _ i
  intro l
  change 0 ≤ Lattice.pair l.val (c.rays j)
  rw [c.dual]
  split <;> simp

end Coweights

end
end PhaseTwo.ManuscriptSpringer
