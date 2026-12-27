import PhaseTwo.ABDimensionRestriction
import PhaseTwo.ABDimensionAll

/-! # The Hilbert series of the Levi restriction kernel -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {E : Type} [Field E] [Algebra K E]
open CharTwo.AstraSprint.Levi
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K B} (ι : L.Hom G)


theorem restriction_surjective (redL : L.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (q : ℕ) :
    Function.Surjective (restriction ι q) := by
  intro y
  have h := ((PhaseTwo.theoremA_levi redL red ι hι).2.2.2.2.1 q).1
  have hy : y.val ∈ (G.FirstExtq q).map ι.pullExt.toLinearMap := h.symm ▸ y.property
  obtain ⟨x,hx,he⟩ := hy
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

omit [CharP K 2] in
theorem rank_surjective {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    [Module.Finite K M] (f : M →ₗ[K] N) (h : Function.Surjective f) :
    Module.finrank K N + Module.finrank K f.ker = Module.finrank K M := by
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top] at he
  exact he

theorem rank_nullity (redL : L.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (q : ℕ) :
    Module.finrank K (L.FirstExtq q) + Module.finrank K (ker ι q) =
      Module.finrank K (G.FirstExtq q) := by
  let := finite_degree red q
  exact rank_surjective (restriction ι q) (restriction_surjective ι redL red hι q)

def kernelSeries : Formal.Series ℕ :=
  Formal.sum (fun q => Module.finrank K (ker ι q)) id Formal.locallyFinite_id

theorem kernelSeries_scalar (E : Type) [Field E] [Algebra K E] [CharP E 2] :
    kernelSeries ι = kernelSeries (ι.scalarExtension E) := by
  exact congrArg (fun b : ℕ → ℕ => Formal.sum b id Formal.locallyFinite_id)
    (funext (finrank_ker ι E))

theorem hilbert_levi (redL : L.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) :
    hilbert L + kernelSeries ι = hilbert G := by
  apply Formal.ext
  intro q
  rw [map_add,coefficient,kernelSeries,Formal.coefficient_id,coefficient]
  exact rank_nullity ι redL red hι q

/-- This formula is independent even of a common geometric extension for G and L. -/
theorem sections_levi (redL : L.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    [IsAlgClosed E] {F : (G.extendField E).Flag} (d : F.Data)
    {J : Type} [Field J] [Algebra K J] [IsAlgClosed J]
    {F' : (L.extendField J).Flag} (d' : F'.Data) :
    sections redL d' + kernelSeries ι = sections red d := by
  rw [← hilbert_series redL d', ← hilbert_series red d]
  exact hilbert_levi ι redL red hι

end
end PhaseTwo.ABDimension
