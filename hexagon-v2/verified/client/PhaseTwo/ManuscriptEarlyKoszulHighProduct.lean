import PhaseTwo.ManuscriptEarlyKoszulDirection
import PhaseTwo.ManuscriptEarlyKoszulFamily

/-! # Large twist multiples of a fixed homogeneous cycle -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable {X Y Z : Slots I} {f : Arrow R X Y} {S : Series d R} {q : d.SectionData}
  {x y : X.idx → A} {u v : A}

variable {r l m : ℕ}

omit [Fintype I] [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem ray_add (d : F.Data) (μ : F.P) (r l : ℕ) :
    (l • direction d μ) + ray d μ r = ray d μ (l+r) := by
  unfold ray
  rw [add_smul]
  abel

theorem ann_up (red : G.Reductive) (hμ : d.Dominant μ) (hm : m ≤ l)
    (ha : d.inducedSpace (m • direction d μ) ≤ ann S q f a (m • direction d μ)) :
    d.inducedSpace (l • direction d μ) ≤ ann S q f a (l • direction d μ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hd := direction_dom red hμ
  have hh := (mult_le ha le_rfl).trans (ann_mul S q f a (m • direction d μ)
    (k • direction d μ))
  rw [add_smul]
  rwa [multiplication red d (dom_mul hd _) (dom_mul hd _)] at hh

theorem high_low (red : G.Reductive) (hμ : d.Dominant μ)
    (hx : x ∈ cycles f (S.twist q (ray d μ r)) b)
    (hu : u ∈ (S.family q μ).space (a,l)) (ha : 0 < size a) (hn : 0 ≤ a) :
    u • x ∈ trivialCycles f (S.twist q (ray d μ (l+r))) (a+b) := by
  rw [family_eq (z := (a,l)) hn] at hu
  change u ∈ d.inducedSpace (l • direction d μ + S.weight a) at hu
  rw [← multiplication red d (dom_mul (direction_dom red hμ) l) (S.dominant hn),
    ← S.piece hn] at hu
  refine Submodule.mul_induction_on hu ?_ ?_
  · intro v hv w hw
    have hh := twist_product hv hx
    rw [ray_add] at hh
    rw [mul_comm,mul_smul]
    exact Basic.mem (Basic.low (by rw [map_add];omega) (by rw [add_sub_cancel_right];exact hw) hh)
  · intro u v hu hv
    rw [add_smul];exact Submodule.add_mem _ hu hv

theorem high_product (red : G.Reductive) (hμ : d.Dominant μ)
    (hx : x ∈ cycles f (S.twist q (ray d μ r)) b)
    (hu : u ∈ (S.family q μ).space (a,l))
    (hb : (n:ℤ) < size b → d.inducedSpace (m • direction d μ) ≤ ann S q f b (m • direction d μ))
    (hm : m ≤ l) (ha : (n:ℤ) < size (a+b)) :
    u • x ∈ trivialCycles f (S.twist q (ray d μ (l+r))) (a+b) := by
  by_cases h : u = 0
  · rw [h,zero_smul];exact Submodule.zero_mem _
  have hn : 0 ≤ a := family_pos hu h
  rcases lt_or_eq_of_le (size_nonneg hn) with h'|h'
  · exact high_low red hμ hx hu h' hn
  have he := size_eq hn h'.symm
  subst a
  rw [zero_add] at ha ⊢
  rw [family_eq (z := (0,l)) le_rfl] at hu
  change u ∈ d.inducedSpace (l • direction d μ+S.weight 0) at hu
  rw [map_zero,add_zero] at hu
  have hk := (ann_up red hμ hm (hb ha) hu).2 _ _ hx
  rw [ray_add] at hk
  exact good_trivial S q (by omega) hk

end
end PhaseTwo.Manuscript.Koszul
