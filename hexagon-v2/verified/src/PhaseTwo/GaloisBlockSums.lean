import PhaseTwo.GaloisBlockAddition
import PhaseTwo.GaloisBlockOrbit

/-! # The finite set of sums of two label orbits -/

noncomputable section
namespace PhaseTwo.GaloisBlock.System
open CharTwo CharTwo.AffineGroup PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 460000

variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)
variable [FiniteDimensional K E]

theorem Grade.on_orbit {δ : Type} {D : δ → Submodule K R} {deg : I → δ}
    {s : System K E R I} (h : s.Grade D deg) {i j : I} (hj : j ∈ s.orbit i) :
    deg j = deg i := by
  obtain ⟨σ,rfl⟩ := s.mem_orbit.mp hj
  exact h.move_grade σ i

variable [Add I]

def sums (i j : I) : Finset I := by
  classical
  exact ((s.orbit i).product (s.orbit j)).image (fun x => x.1 + x.2)

theorem mem_sums {i j k : I} :
    k ∈ s.sums i j ↔ ∃ a ∈ s.orbit i, ∃ b ∈ s.orbit j, a + b = k := by
  classical
  rw [sums,Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    exact ⟨a,(Finset.mem_product.mp h).1,b,(Finset.mem_product.mp h).2,rfl⟩
  rintro ⟨a,ha,b,hb,rfl⟩
  exact ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩

theorem add_mem_sums (i j : I) : i+j ∈ s.sums i j :=
  s.mem_sums.mpr ⟨i,s.member i,j,s.member j,rfl⟩

theorem sums_eq {i j a b : I} (ha : a ∈ s.orbit i) (hb : b ∈ s.orbit j) :
    s.sums a b = s.sums i j := by
  unfold sums
  rw [s.orbit_eq ha,s.orbit_eq hb]

variable {s} {i j k l : I}

theorem Grade.on_sums {δ : Type} [Add δ] {D : δ → Submodule K R} {deg : I → δ}
    (h : s.Grade D deg) (hd : ∀ a b, deg (a+b) = deg a + deg b) (hk : k ∈ s.sums i j) :
    deg k = deg i + deg j := by
  obtain ⟨a,ha,b,hb,rfl⟩ := s.mem_sums.mp hk
  rw [hd,h.on_orbit ha,h.on_orbit hb]

theorem Multiplicative.orbit_sums (h : s.Multiplicative)
    (hk : k ∈ s.sums i j) (hl : l ∈ s.orbit k) : l ∈ s.sums i j := by
  obtain ⟨σ,rfl⟩ := s.mem_orbit.mp hl
  obtain ⟨a,ha,b,hb,rfl⟩ := s.mem_sums.mp hk
  rw [h.move_add]
  exact s.mem_sums.mpr ⟨_,s.move_mem σ ha,_,s.move_mem σ hb,rfl⟩

theorem Multiplicative.sums_iff (h : s.Multiplicative) (hl : l ∈ s.orbit k) :
    l ∈ s.sums i j ↔ k ∈ s.sums i j :=
  ⟨fun hx => h.orbit_sums hx (by rw [s.orbit_eq hl]; exact s.member k),
    fun hx => h.orbit_sums hx hl⟩

theorem Multiplicative.off_sums (h : s.Multiplicative) (hk : k ∉ s.sums i j)
    (x y : E ⊗[K] R) : s.pr k (s.block i x * s.block j y) = 0 := by
  rw [block,block,LinearMap.sum_apply,LinearMap.sum_apply,Finset.sum_mul,map_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.mul_sum,map_sum]
  exact Finset.sum_eq_zero fun b hb =>
    h.off_product (fun e => hk (s.mem_sums.mpr ⟨a,ha,b,hb,e.symm⟩)) x y

theorem Multiplicative.block_zero (h : s.Multiplicative) (hk : k ∉ s.sums i j)
    (x y : E ⊗[K] R) : s.block k (s.block i x * s.block j y) = 0 := by
  rw [block,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun _ hl => h.off_sums (mt (h.sums_iff hl).mp hk) x y

end PhaseTwo.GaloisBlock.System
