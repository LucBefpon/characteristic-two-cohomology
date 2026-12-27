import PhaseTwo.ManuscriptSpringerBasis

/-!
# Root spaces and signed parameters in arbitrary characteristic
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

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem signed_spans (h : d.RootRank) (i : d.signedRoots) {x : G.lie}
    (hx : F.T.Weight i.val x) : ∃ c : K, x = c • d.signedVector i := by
  obtain ⟨u,hu⟩ := (columnBasis h).surjective x
  change d.rootEmbedding u = x at hu
  have hi : i.val ∈ insert 0 d.signedRoots := Finset.mem_insert_of_mem i.property
  have hc : components d u i.val = (if i.val = i.val then x else 0) := by
    apply coefficient_eq (K := K) (insert 0 d.signedRoots) (components d u)
      (fun b => if b = i.val then x else 0) _ i.val hi
    intro t
    rw [column_expansion,hu,hx t,Finset.sum_eq_single_of_mem i.val hi]
    · rw [ite_eq_left rfl]
    intro j _ hj
    rw [ite_eq_right hj,smul_zero]
  rw [components,dite_eq_left i.property,ite_eq_left rfl] at hc
  exact ⟨_,hc.symm⟩

theorem line (g : Geometry d) (hr : d.RootRank) (a : F.P) (ha : a ∈ d.signedRoots) :
    ∃ q : F.Parameter a, PhaseTwo.Manuscript.Forms.Parameter.vector q ≠ 0 ∧
      ∀ x : G.lie, F.T.Weight a x → ∃ c : K, x = c • PhaseTwo.Manuscript.Forms.Parameter.vector q := by
  obtain ⟨q,hq⟩ := g.lift ha (d.signedVector_weight ⟨a,ha⟩)
  refine ⟨q,?_,fun x hx => ?_⟩
  · rw [hq]
    exact d.signedVector_ne _
  rw [hq]
  exact signed_spans hr _ hx

end
end PhaseTwo.ManuscriptSpringer
