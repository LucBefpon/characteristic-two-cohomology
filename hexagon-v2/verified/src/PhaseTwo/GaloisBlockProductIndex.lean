import PhaseTwo.GaloisBlockProduct
import PhaseTwo.GaloisBlockIndex

/-! # Orbit indices in a product, independent of all representatives -/

noncomputable section
namespace PhaseTwo.GaloisBlock.System
open CharTwo CharTwo.AffineGroup PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 460000

variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)
variable [FiniteDimensional K E] [Add I]

/-- A pair of orbit summands can meet precisely these output summands. -/
def productIndices (a b : s.Index) : Finset s.Index := by
  classical
  exact (a.val.product b.val).image (fun z => s.index (z.1 + z.2))

theorem mem_productIndices {a b c : s.Index} :
    c ∈ s.productIndices a b ↔ ∃ i ∈ a.val, ∃ j ∈ b.val, i + j ∈ c.val := by
  classical
  obtain ⟨k,rfl⟩ := s.index_onto c
  rw [productIndices,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,j⟩,h,e⟩
    exact ⟨i,(Finset.mem_product.mp h).1,j,(Finset.mem_product.mp h).2,s.index_iff.mp e⟩
  rintro ⟨i,hi,j,hj,hk⟩
  exact ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,s.index_iff.mpr hk⟩

variable {s}

theorem Multiplicative.index_sums (h : s.Multiplicative) (i j k : I) :
    s.index k ∈ s.productIndices (s.index i) (s.index j) ↔ k ∈ s.sums i j := by
  rw [s.mem_productIndices]
  constructor
  · rintro ⟨a,ha,b,hb,hk⟩
    exact (h.sums_iff hk).mp (s.mem_sums.mpr ⟨a,ha,b,hb,rfl⟩)
  intro hk
  obtain ⟨a,ha,b,hb,rfl⟩ := s.mem_sums.mp hk
  exact ⟨a,ha,b,hb,s.member _⟩

theorem Grade.on_productIndices {δ : Type} [Add δ] {D : δ → Submodule K R}
    {deg : I → δ} (d : s.Grade D deg) (hd : ∀ i j, deg (i+j) = deg i + deg j)
    {a b c : s.Index} (hc : c ∈ s.productIndices a b) :
    deg (s.choose c) = deg (s.choose a) + deg (s.choose b) := by
  obtain ⟨i,hi,j,hj,hk⟩ := s.mem_productIndices.mp hc
  have e : ∀ (u : s.Index), s.orbit (s.choose u) = u.val :=
    fun u => congrArg Subtype.val (s.index_choose u)
  rw [← e a] at hi
  rw [← e b] at hj
  rw [← e c] at hk
  rw [← d.on_orbit hk,hd,d.on_orbit hi,d.on_orbit hj]

variable [IsGalois K E]

theorem Multiplicative.projection_support (h : s.Multiplicative) (a b c : s.Index) :
    (∃ x y, s.projection c (s.projection a x * s.projection b y) ≠ 0) ↔
      c ∈ s.productIndices a b := by
  obtain ⟨i,rfl⟩ := s.index_onto a
  obtain ⟨j,rfl⟩ := s.index_onto b
  obtain ⟨k,rfl⟩ := s.index_onto c
  rw [s.projection_index,s.projection_index,s.projection_index,h.index_sums,h.product_support]

theorem Multiplicative.projection_zero (h : s.Multiplicative)
    {a b c : s.Index} (hc : c ∉ s.productIndices a b) (x y : R) :
    s.projection c (s.projection a x * s.projection b y) = 0 :=
  Classical.byContradiction fun hz => hc ((h.projection_support a b c).mp ⟨x,y,hz⟩)

end PhaseTwo.GaloisBlock.System
