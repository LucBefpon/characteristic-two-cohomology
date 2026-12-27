import PhaseTwo.ManuscriptEarlyKoszulBound

/-! # Halving a grading supported in even degrees -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {R : RingParts K A I} {H : ℤ → B → Prop}

def Half {B : Type} (H : ℤ → B → Prop) (p : ℤ) (x : B) : Prop := H (2*p) x

def EntirelyEven {B : Type} [Zero B] (H : ℤ → B → Prop) : Prop :=
  ∀ (p : ℤ) x, H p x → x ≠ 0 → ∃ j : ℤ, p = 2*j

def halfGrading (L : Grading (algebraMap K B) H) (he : EntirelyEven H) :
    Grading (algebraMap K B) (Half H) where
  proj p := L.proj (2*p)
  homogeneous _ x := L.homogeneous _ x
  on_pure {p x} hx q := by
    rw [L.on_pure (show H (2*p) x from hx)]
    simp only [mul_right_inj' (show (2:ℤ) ≠ 0 by decide)]
  decompose x := by
    obtain ⟨S,hS⟩ := L.decompose x
    let T := S.filter fun p => L.proj p x ≠ 0
    have hT (p : ℤ) (hp : p ∈ T) : 2 * (p/2) = p := by
      obtain ⟨j,h⟩ := he p _ (L.homogeneous p x) (Finset.mem_filter.mp hp).2
      omega
    refine ⟨T.image (fun p => p / 2),?_⟩
    rw [Finset.sum_image]
    · refine (Finset.sum_congr rfl (fun p hp => congrArg (fun k => L.proj k x) (hT p hp))).trans ?_
      refine Eq.trans ?_ hS
      exact Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn =>
        Classical.byContradiction fun ha => hn (Finset.mem_filter.mpr ⟨hp,ha⟩)
    intro p hp q hq h
    change p/2 = q/2 at h
    rw [← hT p hp,← hT q hq,h]
  multiply {p q x y} hx hy := by
    rw [Half,mul_add]
    exact L.multiply hx hy
  scalar c := by rw [Half,mul_zero];exact L.scalar c
  positive {p x} hp hx := L.positive (show 2*p < 0 by omega) hx

namespace Filtered
variable [Fintype I] (Dg : Filtered R B H)
    (hd : ∀ a, 0 ≤ a → Dg.degree a = 2*size a)

include hd in
theorem even : EntirelyEven H := by
  intro p x hp hn
  by_contra h
  have aux (k : ℕ) (m : ℤ) (hm : m < k) (hx : x ∈ Dg.W.space m) : False := by
    induction k generalizing m with
    | zero =>
      have h0 : x ∈ Dg.W.space (-1) := Dg.W.mono (by omega) hx
      rw [Dg.bottom,Submodule.mem_bot] at h0
      exact hn h0
    | succ k ih =>
      apply ih (m-1) (by omega)
      apply (Dg.symb_lower hx).mp
      ext a
      rw [coeff_zero,Finsupp.zero_apply]
      by_contra ha
      exact h ⟨size a,(Dg.symb_coord hx hp ha).2.symm.trans
        (hd _ (R.pos (Dg.symb_mem hx _) ha))⟩
  obtain ⟨m,hm⟩ := Dg.W.exhaustive x
  exact aux (m.toNat+1) m (by omega) hm

def halved : Filtered R B (Half H) where
  grading := halfGrading Dg.grading (Dg.even hd)
  W := Dg.W
  bottom := Dg.bottom
  h := Dg.h
  degree := size
  hpos := Dg.hpos
  positive {a} ha hn := lt_of_le_of_ne (size_nonneg ha) fun h => hn (size_eq ha h.symm)
  image := Dg.image
  inj := Dg.inj
  mem := Dg.mem
  height := Dg.height
  internal {m p} x hx a hn := by
    have h := Dg.internal x (show H (2*p) x.val from hx) a hn
    rw [hd _ (R.pos (Dg.mem _ _) hn)] at h
    omega
  lift {a u} hu := by
    by_cases h : u = 0
    · exact ⟨0,Submodule.zero_mem (Dg.grading.part _),by rw [map_zero,map_zero,h,single_zero]⟩
    obtain ⟨x,hx,he⟩ := Dg.lift hu
    rw [hd a (R.pos hu h)] at hx
    exact ⟨x,hx,he⟩

end Filtered

end
end PhaseTwo.Manuscript.Koszul
