import ProjBridgeOverlaps

/-! Derive separatedness from the explicit incidence of standard opens.
The full diagonal in Spec(Tᵢ ⊗ Tⱼ) is the zero locus of the kernel of
multiplication into E. Both contractions alone would be insufficient. -/
noncomputable section
namespace ProjBridge
open Char2Atlas PrimeSpectrum Algebra.TensorProduct CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]

namespace Diagonal
variable {R : Type} [CommRing R] [Algebra K R] (μ : R →ₐ[K] E) (q : PrimeSpectrum R)
    (hq : q ∈ zeroLocus (RingHom.ker μ : Set R))

include hq in
theorem equal_image {w v : R} (h : μ w = μ v) : w ∈ q.asIdeal ↔ v ∈ q.asIdeal := by
  have hm : w - v ∈ q.asIdeal := by
    apply hq
    change μ (w - v) = 0
    rw [map_sub,h,sub_self]
  exact ⟨fun hw => by simpa only [sub_sub_cancel] using q.asIdeal.sub_mem hw hm,
    fun hv => by simpa only [sub_add_cancel] using q.asIdeal.add_mem hm hv⟩

include hq in
theorem avoids {b c : R} (h : μ b * μ c = 1) : b ∉ q.asIdeal := by
  intro hb
  exact q.isPrime.one_notMem ((equal_image μ q hq (w := b*c) (v := 1)
    (by rw [map_mul,h,map_one])).mp (q.asIdeal.mul_mem_right _ hb))

include hq in
theorem cleared {w b v : R} {n : ℕ} (hb : b ∉ q.asIdeal)
    (h : μ w * μ b ^ n = μ v) : w ∈ q.asIdeal ↔ v ∈ q.asIdeal := by
  have hm : w * b^n ∈ q.asIdeal ↔ v ∈ q.asIdeal :=
    equal_image μ q hq (by rw [map_mul,map_pow,h])
  refine Iff.trans ?_ hm
  exact ⟨q.asIdeal.mul_mem_right _, fun e => (q.isPrime.mem_or_mem e).resolve_right
    (fun u => hb (q.isPrime.mem_of_pow_mem n u))⟩

end Diagonal

variable {L : Y → Subalgebra K E} [∀ y, IsLocalRing (L y)]
    {A B : Subalgebra K E}

omit [TopologicalSpace Y] in
theorem diagonal_vanish {y : Y} (ha : A ≤ L y) (hb : B ≤ L y) :
    Affine.diagonalPoint ha hb ∈ zeroLocus (RingHom.ker (productMap A.val B.val) :
      Set (A ⊗[K] B)) := by
  intro w hw
  have e : productMap (Subalgebra.inclusion ha) (Subalgebra.inclusion hb) w = 0 :=
    Subtype.ext ((Affine.product_val ha hb w).trans hw)
  change productMap (Subalgebra.inclusion ha) (Subalgebra.inclusion hb) w ∈
    IsLocalRing.maximalIdeal (L y)
  rw [e]
  exact Ideal.zero_mem _

namespace Coordinates
variable {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (p : Coordinates T) (a : P.Cover T) (h : p.Overlaps a)

include h in
theorem clear_product (i j : ι) (w : T i ⊗[K] T j) :
    ∃ n : ℕ, ∃ t : T i,
      productMap (T i).val (T j).val w * (p.ratioElem i j : E) ^ n = (t : E) := by
  obtain ⟨n,t,_,he⟩ := clear_on_basic (J := (⊤ : Ideal (T i))) (b := p.ratioElem i j)
    (z := productMap (T i).val (T j).val w) (by
      intro q hq
      rw [localIdeal_top, ← (a.charts i).localRing]
      have hi := (a.charts i).le_at ((a.charts i).mem_domain q)
      have hj := (a.charts j).le_at ((p.chart_mem a h i j q).mpr hq)
      rw [← Affine.product_val hi hj]
      exact Subtype.property _)
  exact ⟨n,t,he⟩

variable [∀ y, IsLocalRing (P.stalks y)]

include h in
theorem diagonal_eq (i j : ι) :
    (a.charts i).diagonal (a.charts j) = zeroLocus (RingHom.ker
      (productMap (T i).val (T j).val) : Set (T i ⊗[K] T j)) := by
  let μ := productMap (T i).val (T j).val
  let f : T i →ₐ[K] T i ⊗[K] T j := includeLeft
  let g : T j →ₐ[K] T i ⊗[K] T j := includeRight
  let b := p.ratioElem i j
  have ef (z : T i) : μ (f z) = (z : E) := product_left _ _ _
  have eg (z : T j) : μ (g z) = (z : E) := product_right _ _ _
  apply Set.ext
  intro q
  constructor
  · rintro ⟨y,hi,hj,rfl⟩
    exact diagonal_vanish _ _
  · intro hq
    let r := comap f.toRingHom q
    have hq' : f b ∉ q.asIdeal :=
      Diagonal.avoids μ q hq (c := g (p.ratioElem j i)) (by rw [ef,eg]; exact p.inverse_ratio i j)
    have hj := (p.chart_mem a h i j r).mpr hq'
    let hi := (a.charts i).mem_domain r
    let u := (a.charts i).le_at hi
    let v := (a.charts j).le_at hj
    let d := Affine.diagonalPoint u v
    have hd : f b ∉ d.asIdeal := fun ha => hq' (((a.charts i).diagonal_left r u v b).mp ha)
    refine ⟨_,hi,hj,?_⟩
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro w
    obtain ⟨n,t,he⟩ := p.clear_product a h i j w
    have eq : μ w * μ (f b)^n = μ (f t) := by rw [ef,ef]; exact he
    exact (Diagonal.cleared μ q hq hq' eq).trans
      (((a.charts i).diagonal_left r u v t).symm.trans
        (Diagonal.cleared μ d (diagonal_vanish u v) hd eq).symm)

include h in
theorem separated : ClosedDiagonal a.charts := by
  intro i j
  rw [p.diagonal_eq a h]
  exact isClosed_zeroLocus _

end Coordinates
end ProjBridge
end
