import PhaseTwo.GaloisBlockProductIndex
import PhaseTwo.GaloisBlockDirect

/-! # A product is the sum of its projections onto exactly the potential orbit summands -/

noncomputable section
namespace PhaseTwo.GaloisBlock.System
open CharTwo CharTwo.AffineGroup PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 460000

variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)
variable [FiniteDimensional K E] [IsGalois K E] [Add I]
variable {s} (h : s.Multiplicative)
include h

theorem Multiplicative.projection_product (a b : s.Index) (x y : R) :
    ∑ c ∈ s.productIndices a b, s.projection c (s.projection a x * s.projection b y) =
      s.projection a x * s.projection b y :=
  s.projection_total _ fun c hc => (h.projection_support a b c).mp ⟨x,y,hc⟩

theorem Multiplicative.piece_product {a b : s.Index} {x y : R}
    (hx : x ∈ s.piece a) (hy : y ∈ s.piece b) :
    ∑ c ∈ s.productIndices a b, s.projection c (x*y) = x*y := by
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  exact h.projection_product a b r t

theorem Multiplicative.piece_support (a b c : s.Index) :
    (∃ x ∈ s.piece a, ∃ y ∈ s.piece b, s.projection c (x*y) ≠ 0) ↔
      c ∈ s.productIndices a b := by
  rw [← h.projection_support a b c]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,he⟩
    exact ⟨x,y,he⟩
  rintro ⟨x,y,he⟩
  exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,he⟩

/-- The finite orbit sum is the least sum of whole summands containing every product. -/
theorem Multiplicative.product_le_iff (a b : s.Index) (t : Set s.Index) :
    s.piece a * s.piece b ≤ ⨆ c ∈ t, s.piece c ↔ ↑(s.productIndices a b) ⊆ t := by
  constructor
  · intro hs c hc
    by_contra hn
    have hz : (⨆ d ∈ t, s.piece d) ≤ LinearMap.ker (s.projection c) := by
      refine iSup_le fun d => iSup_le fun hd => ?_
      rintro _ ⟨x,rfl⟩
      exact LinearMap.congr_fun (s.projection_orth (show c ≠ d from fun e => hn (e ▸ hd))) x
    obtain ⟨x,hx,y,hy,he⟩ := (h.piece_support a b c).mpr hc
    exact he (hz (hs (Submodule.mul_mem_mul hx hy)))
  intro ht
  refine Submodule.mul_le.mpr fun x hx y hy => ?_
  rw [← h.piece_product hx hy]
  refine Submodule.sum_mem _ fun c hc => ?_
  apply Submodule.mem_iSup_of_mem c
  apply Submodule.mem_iSup_of_mem (ht hc)
  exact ⟨_,rfl⟩

theorem Multiplicative.product_le (a b : s.Index) :
    s.piece a * s.piece b ≤ ⨆ c ∈ s.productIndices a b, s.piece c :=
  (h.product_le_iff a b _).mpr (Set.Subset.refl _)

end PhaseTwo.GaloisBlock.System
