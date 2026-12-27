import PhaseTwo.MultiplicityPieces
import Mathlib.RingTheory.Ideal.Colon

/-!
# Homogeneous ideals and annihilators in the tangent ring
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {m : Ideal R} {i j : ℕ} {x y : Tangent m} {I J : Ideal (Tangent m)}

def Graded (I : Ideal (Tangent m)) : Prop :=
  ∀ x ∈ I, ∀ i, proj (adic m) i x ∈ I

abbrev plus (I : Ideal (Tangent m)) (x : Tangent m) := I ⊔ Ideal.span {x}

abbrev colon (I : Ideal (Tangent m)) (x : Tangent m) := I.colon {x}

theorem mem_colon : y ∈ colon I x ↔ x * y ∈ I := by
  simp only [colon,Submodule.mem_colon,Set.mem_singleton_iff,forall_eq,smul_eq_mul,mul_comm]

theorem le_colon (I : Ideal (Tangent m)) (x : Tangent m) : I ≤ colon I x :=
  fun _ hy => mem_colon.mpr (I.mul_mem_left x hy)

theorem lt_plus (hx : x ∉ I) : I < plus I x := by
  refine lt_of_le_not_ge le_sup_left ?_
  intro h
  exact hx (h (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))))

theorem mem_plus : y ∈ plus I x ↔ ∃ b ∈ I, ∃ z, b + x * z = y := by
  constructor
  · intro hy
    obtain ⟨b,hb,a,ha,h⟩ := Submodule.mem_sup.mp hy
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp ha
    exact ⟨b,hb,z,h⟩
  rintro ⟨b,hb,z,rfl⟩
  exact Submodule.mem_sup.mpr ⟨b,hb,x*z,Ideal.mem_span_singleton.mpr ⟨z,rfl⟩,rfl⟩

theorem Graded.colon_ideal (h : Graded I) (hx : x ∈ piece K m i) : Graded (colon I x) := by
  intro y hy j
  rw [mem_colon,← project_mul hx]
  exact h _ (mem_colon.mp hy) _

theorem Graded.plus_ideal (h : Graded I) (hx : x ∈ piece K m i) : Graded (plus I x) := by
  intro y hy j
  obtain ⟨b,hb,z,rfl⟩ := mem_plus.mp hy
  rw [map_add]
  by_cases hj : j < i
  · rw [project_mul_low hx z hj,add_zero]
    exact Submodule.mem_sup_left (h _ hb _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
  rw [project_mul hx]
  exact mem_plus.mpr ⟨_,h _ hb _,_,rfl⟩

theorem Graded.bot (m : Ideal R) : Graded (⊥ : Ideal (Tangent m)) := by
  rintro x hx i
  rw [Ideal.mem_bot] at hx ⊢
  rw [hx,map_zero]

theorem Graded.of_squares [CharP (Tangent m) 2] (h : ∀ z, z ∈ I ↔ z^2 = 0) : Graded I := by
  intro z hz i
  rw [h,← project_square,(h z).mp hz,map_zero]

theorem exists_part_not_mem (hx : x ∉ I) : ∃ i, proj (adic m) i x ∉ I := by
  by_contra! h
  obtain ⟨p,rfl⟩ := grMk_surjective (adic m) x
  apply hx
  rw [← sum_term]
  exact I.sum_mem fun i _ => by simpa only [proj_grMk] using h i

theorem Graded.exists_piece (K : Type) [Field K] [Algebra K R]
    (h : Graded J) (hne : ¬ J ≤ I) :
    ∃ i x, x ∈ piece K m i ∧ x ∈ J ∧ x ∉ I := by
  obtain ⟨x,hx,h'⟩ := Set.not_subset.mp hne
  obtain ⟨i,hi⟩ := exists_part_not_mem h'
  exact ⟨i,_,project_piece _ x,h _ hx i,hi⟩

theorem exists_homogeneous_denominator (hx : x ∈ piece K m i)
    (h : ∃ y, y ∉ J ∧ y * x = 0) :
    ∃ j y, y ∈ piece K m j ∧ y ∉ J ∧ x * y = 0 := by
  obtain ⟨y,hy,hxy⟩ := h
  obtain ⟨j,hj⟩ := exists_part_not_mem hy
  refine ⟨j,_,project_piece j y,hj,?_⟩
  rw [← project_mul hx,mul_comm,hxy,map_zero]

end
end PhaseTwo.Multiplicity
