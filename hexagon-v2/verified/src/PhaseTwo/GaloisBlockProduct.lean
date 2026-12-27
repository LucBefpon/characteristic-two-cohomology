import PhaseTwo.GaloisBlockSums
import PhaseTwo.GaloisBlockOrthogonal

/-! # Exact support of products of descended orbit summands -/

noncomputable section
namespace PhaseTwo.GaloisBlock.System
open CharTwo CharTwo.AffineGroup PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 460000

variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)
variable [FiniteDimensional K E]

theorem ground_product_zero [IsGalois K E] (i j k : I)
    (h0 : ∀ x y, s.ground k (s.ground i x * s.ground j y) = 0) (x y : E ⊗[K] R) :
    s.block k (s.block i x * s.block j y) = 0 := by
  rw [← s.ground_base,← s.ground_base,← s.ground_base]
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [map_add,add_mul,map_add,hx,hz,add_zero]
  | tmul c r =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add,mul_add,map_add,hy,hz,add_zero]
    | tmul d t =>
      rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
        Algebra.TensorProduct.tmul_mul_tmul,LinearMap.baseChange_tmul,h0,TensorProduct.tmul_zero]

variable {s} [Add I] (h : s.Multiplicative)
include h

theorem Multiplicative.block_witness {i j k : I} (hk : k ∈ s.sums i j) :
    ∃ x y, s.block i x * s.block j y ≠ 0 ∧
      s.block k (s.block i x * s.block j y) = s.block i x * s.block j y := by
  obtain ⟨a,ha,b,hb,rfl⟩ := s.mem_sums.mp hk
  obtain ⟨x,y,hx⟩ := h.nonzero a b
  refine ⟨s.pr a x,s.pr b y,?_⟩
  rw [s.block_pr_of_mem ha,s.block_pr_of_mem hb]
  refine ⟨hx,?_⟩
  rw [← h.product a b x y,s.block_pr_of_mem (s.member (a+b))]

theorem Multiplicative.block_support (i j k : I) :
    (∃ x y, s.block k (s.block i x * s.block j y) ≠ 0) ↔ k ∈ s.sums i j := by
  constructor
  · rintro ⟨x,y,hxy⟩
    exact Classical.byContradiction fun hk => hxy (h.block_zero hk x y)
  intro hk
  obtain ⟨x,y,hz,he⟩ := h.block_witness hk
  exact ⟨x,y,by rw [he]; exact hz⟩

variable [IsGalois K E]

theorem Multiplicative.ground_zero {i j k : I} (hk : k ∉ s.sums i j) (x y : R) :
    s.ground k (s.ground i x * s.ground j y) = 0 := by
  apply GaloisProjection.one_injective (K := K) (M := R) E
  have hz := h.block_zero hk ((1:E) ⊗ₜ[K] x) ((1:E) ⊗ₜ[K] y)
  rw [s.ground_tmul,s.ground_tmul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,
    s.ground_tmul] at hz
  simpa only [TensorProduct.tmul_zero] using hz

theorem Multiplicative.product_support (i j k : I) :
    (∃ x y, s.ground k (s.ground i x * s.ground j y) ≠ 0) ↔ k ∈ s.sums i j := by
  constructor
  · rintro ⟨x,y,hxy⟩
    exact Classical.byContradiction fun hk => hxy (h.ground_zero hk x y)
  intro hk
  obtain ⟨x,y,hxy⟩ := (h.block_support i j k).mpr hk
  by_contra! h0
  exact hxy (s.ground_product_zero i j k h0 x y)

end PhaseTwo.GaloisBlock.System
