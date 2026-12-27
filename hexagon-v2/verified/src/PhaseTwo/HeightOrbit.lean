import PhaseTwo.HeightSpecialize

/-!
# Transporting a rational subrepresentation

Every T-point preserves the T-span of the transported vectors. The proof
uses all coefficients of the coaction on the original subspace.
-/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {T : Type} [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
  (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))

theorem pointOver_transfer (g : L →ₐ[K] T) (p : (G.extendField L).Point L) (z : L ⊗[K] A) :
    pointOver g (transfer G g p) z = g (p.eval z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c a =>
    rw [pointOver_tmul,transfer_eval,Scalar.map_tmul L p.eval c,smul_eq_mul,map_mul]

include he in
theorem transport_point (g : L →ₐ[K] T) (p : (G.extendField L).Point L) (x : S) :
    Y.rep.onTest T (transfer G g p) (transport h g x) =
      transport h g (Y.rep.onPoints p x) := by
  rw [test_transport h he]
  change _ = transport h g (Bar.FiniteGroup.slice p.eval.toLinearMap (Y.ρ x))
  generalize Y.ρ x = z
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add,hy,hz]
  | tmul y a =>
    rw [transportedEval_tmul,pointOver_transfer,Bar.FiniteGroup.slice_simple,transport_smul]
    rfl

def moved (g : L →ₐ[K] T) (W : Submodule L S) : Submodule T (T ⊗[L] S) :=
  Submodule.span T (transport h g '' (W : Set S))

theorem moved_mem (g : L →ₐ[K] T) {W : Submodule L S} {x : S} (hx : x ∈ W) :
    transport h g x ∈ moved h g W :=
  Submodule.subset_span ⟨x,hx,rfl⟩

variable {W : Submodule L S}
  (hw : ∀ u : (G.extendField L).Dual, ∀ x ∈ W, Y.rep.action u x ∈ W)

include hw he in
theorem test_mem (g : L →ₐ[K] T) (p : (G.extendField L).Point T) {x : S} (hx : x ∈ W) :
    Y.rep.onTest T p (transport h g x) ∈ moved h g W := by
  rw [test_transport h he]
  let b := Module.Basis.ofVectorSpace L (L ⊗[K] A)
  obtain ⟨s,hs⟩ := Bar.FiniteGroup.slices_finite b (Y.ρ x)
  rw [← hs s (Finset.Subset.refl s),map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [transportedEval_tmul]
  exact Submodule.smul_mem _ _ (moved_mem h g
    (hw (Dual.ofLin _ (b.coord i)) x hx))

include hw he in
theorem moved_stable (g : L →ₐ[K] T) (p : (G.extendField L).Point T) {z : T ⊗[L] S}
    (hz : z ∈ moved h g W) : Y.rep.onTest T p z ∈ moved h g W := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,hx,rfl⟩ := hz
    exact test_mem h he hw g p hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

end
end PhaseTwo.HeightField
