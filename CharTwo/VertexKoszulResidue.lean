import CharTwo.VertexKoszul
import CharTwo.VertexRegular

/-!
# Koszul cochains with coefficients modulo an ideal

Degreewise support tests allow the ordinary subset differential to be
used modulo any ideal. The contraction at a generator gives annihilation
by the entire parameter ideal, in each degree including degree zero.
-/

noncomputable section
namespace CharTwo.Vertex.Stage.Residue

open Regular Frontier.Cech
set_option autoImplicit false

variable {ι R : Type} [CommRing R] [DecidableEq ι]
    {r : ι → R} {I J : Ideal R} {p : ℕ} {x y : Terms ι R} {a : R}

/-- Only the entries on faces of cardinality p need vanish. -/
def ZeroAt (I : Ideal R) (p : ℕ) (x : Terms ι R) : Prop :=
  ∀ s, s.card = p → x s ∈ I

def Cycle (r : ι → R) (I : Ideal R) (p : ℕ) (x : Terms ι R) : Prop :=
  ZeroAt I (p+1) (diff r x)

def Boundary (r : ι → R) (I : Ideal R) (p : ℕ) (x : Terms ι R) : Prop :=
  ∃ y, ZeroAt I p (x - diff r y)

theorem diff_smul (r : ι → R) (a : R) (x : Terms ι R) :
    diff r (a • x) = a • diff r x := by
  funext s
  rw [diff_apply,Pi.smul_apply,smul_eq_mul,diff_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

omit [DecidableEq ι] in
theorem ZeroAt.mono (hx : ZeroAt I p x) (h : I ≤ J) : ZeroAt J p x :=
  fun s hs => h (hx s hs)

omit [DecidableEq ι] in
theorem ZeroAt.smul (hx : ZeroAt I p x) (a : R) : ZeroAt I p (a • x) :=
  fun s hs => Ideal.mul_mem_left _ a (hx s hs)

omit [DecidableEq ι] in
theorem ZeroAt.add (hx : ZeroAt I p x) (hy : ZeroAt I p y) : ZeroAt I p (x+y) :=
  fun s hs => Ideal.add_mem _ (hx s hs) (hy s hs)

omit [DecidableEq ι] in
theorem ZeroAt.sub (hx : ZeroAt I p x) (hy : ZeroAt I p y) : ZeroAt I p (x-y) :=
  fun s hs => Ideal.sub_mem _ (hx s hs) (hy s hs)

theorem ZeroAt.d (hx : ZeroAt I p x) (r : ι → R) : ZeroAt I (p+1) (diff r x) := by
  intro s hs
  rw [diff_apply]
  exact Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _
    (hx _ (by rw [Finset.card_erase_of_mem hi,hs,Nat.add_sub_cancel]))

theorem ZeroAt.boundary (hx : ZeroAt I p x) (r : ι → R) : Boundary r I p x :=
  ⟨0,by rw [map_zero,sub_zero];exact hx⟩

theorem Boundary.add (hx : Boundary r I p x) (hy : Boundary r I p y) :
    Boundary r I p (x+y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact ⟨u+v,by rw [map_add,add_sub_add_comm];exact hu.add hv⟩

theorem Boundary.smul (hx : Boundary r I p x) (a : R) : Boundary r I p (a • x) := by
  obtain ⟨u,hu⟩ := hx
  exact ⟨a • u,by rw [diff_smul,← smul_sub];exact hu.smul _⟩

theorem Boundary.zero (hx : Boundary r I 0 x) : x ∅ ∈ I := by
  obtain ⟨u,hu⟩ := hx
  have h := hu ∅ rfl
  rwa [Pi.sub_apply,diff_apply,Finset.sum_empty,sub_zero] at h

theorem Cycle.smul (hx : Cycle r I p x) (a : R) : Cycle r I p (a • x) := by
  rw [Cycle,diff_smul]
  exact ZeroAt.smul hx _

theorem Cycle.generator [CharP R 2] (hx : Cycle r I p x) (i : ι) :
    Boundary r I p (r i • x) := by
  refine ⟨cut i x,fun s hs => ?_⟩
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i ∈ s
  · rw [diff_cut_at i x hi,sub_self]
    exact Ideal.zero_mem _
  rw [CharTwo.sub_eq_add,← diff_insert i x hi]
  exact hx _ (by rw [Finset.card_insert_of_notMem hi,hs])

theorem Cycle.annihilate [CharP R 2] [Fintype ι] (hx : Cycle r I p x)
    (ha : a ∈ generated r Finset.univ) : Boundary r I p (a • x) := by
  change a ∈ Submodule.span R (r '' ((Finset.univ : Finset ι) : Set ι)) at ha
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨i,_,rfl⟩ := hb
    exact hx.generator i
  | zero =>
    rw [zero_smul]
    exact ZeroAt.boundary (fun _ _ => Ideal.zero_mem _) _
  | add b c _ _ hb hc => rw [add_smul];exact hb.add hc
  | smul b c _ hc => rw [smul_eq_mul,← smul_smul];exact hc.smul b

theorem Boundary.top [Fintype ι] (h : Boundary r ⊥ (Fintype.card ι) (fun _ => a)) :
    a ∈ generated r Finset.univ := by
  obtain ⟨y,hy⟩ := h
  have he := hy Finset.univ Finset.card_univ
  rw [Pi.sub_apply,Ideal.mem_bot,sub_eq_zero] at he
  rw [he,diff_apply]
  exact Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (generator_mem _ hi)

end CharTwo.Vertex.Stage.Residue
