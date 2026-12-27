import CharTwo.VertexCover
import Frontier.CechFaces

/-!
# A finite denominator stage of the augmented Čech complex

The Koszul cochains on `w` use the same subsets as the augmented cover.
Their transition maps encode multiplication by a common power of each
denominator. The signed and signless formulas agree in characteristic two.
We only require that every element of the coefficient ring doubles to zero,
which is also valid when a localization is the zero ring.
-/

noncomputable section
namespace CharTwo.Vertex.Stage
open Frontier.Cech

set_option autoImplicit false

variable {ι R : Type} [CommRing R] [DecidableEq ι]

abbrev Terms (ι R : Type) := Finset ι → R

/-- Cochains supported on the `p`-th column. -/
def Column (p : ℕ) (x : Terms ι R) : Prop := ∀ s, s.card ≠ p → x s = 0

/-- The cochain vanishes whenever fewer than `c` extra variables occur
outside the specified parameter set `J`. -/
def Low (J : Finset ι) (c : ℕ) (x : Terms ι R) : Prop :=
  ∀ s, (s \ J).card < c → x s = 0

def diff (w : ι → R) : Terms ι R →+ Terms ι R :=
  AddMonoidHom.mk' (fun x s => ∑ i ∈ s, w i * x (s.erase i)) (by
    intro x y
    funext s
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib])

def scale (u : ι → R) : Terms ι R →+ Terms ι R :=
  AddMonoidHom.mk' (fun x s => (∏ i ∈ s, u i) * x s) (by
    intro x y
    funext s
    exact mul_add _ _ _)

theorem diff_apply (w : ι → R) (x : Terms ι R) (s : Finset ι) :
    diff w x s = ∑ i ∈ s, w i * x (s.erase i) := rfl

omit [DecidableEq ι] in
theorem scale_apply (u : ι → R) (x : Terms ι R) (s : Finset ι) :
    scale u x s = (∏ i ∈ s, u i) * x s := rfl

theorem scale_diff (u w : ι → R) (x : Terms ι R) :
    scale u (diff w x) = diff (u*w) (scale u x) := by
  funext s
  rw [scale_apply,diff_apply,diff_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [scale_apply,Pi.mul_apply,← Finset.mul_prod_erase s u hi,mul_mul_mul_comm]

omit [DecidableEq ι] in
theorem scale_scale (u w : ι → R) (x : Terms ι R) :
    scale u (scale w x) = scale (u*w) x := by
  funext s
  rw [scale_apply,scale_apply,scale_apply]
  simp only [Pi.mul_apply,Finset.prod_mul_distrib,mul_assoc]

variable {J : Finset ι} {p c : ℕ} {x y : Terms ι R} {w : ι → R}

omit [DecidableEq ι] in
theorem Column.add (hx : Column p x) (hy : Column p y) : Column p (x+y) := by
  intro s hs
  rw [Pi.add_apply,hx s hs,hy s hs,add_zero]

omit [DecidableEq ι] in
theorem Column.sub (hx : Column p x) (hy : Column p y) : Column p (x-y) := by
  intro s hs
  rw [Pi.sub_apply,hx s hs,hy s hs,sub_zero]

omit [DecidableEq ι] in
theorem Column.scaled (hx : Column p x) (u : ι → R) : Column p (scale u x) := by
  intro s hs
  rw [scale_apply,hx s hs,mul_zero]

theorem Column.d (hx : Column p x) (w : ι → R) : Column (p+1) (diff w x) := by
  intro s hs
  apply Finset.sum_eq_zero
  intro i hi
  have hp : (s.erase i).card ≠ p := by
    rw [Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  rw [hx _ hp,mul_zero]

theorem Column.cut (hx : Column (p+1) x) (i : ι) : Column p (Frontier.Cech.cut i x) := by
  intro s hs
  unfold Frontier.Cech.cut
  split
  · rfl
  next hi =>
    exact hx _ (by rw [Finset.card_insert_of_notMem hi]; omega)

theorem Low.add (hx : Low J c x) (hy : Low J c y) : Low J c (x+y) := by
  intro s hs
  rw [Pi.add_apply,hx s hs,hy s hs,add_zero]

theorem Low.cut (hx : Low J c x) {i : ι} (hi : i ∈ J) : Low J c (Frontier.Cech.cut i x) := by
  intro s hs
  unfold Frontier.Cech.cut
  split
  · rfl
  have he : insert i s \ J = s \ J := by
    ext j
    by_cases hj : j = i
    · subst j; simp [hi]
    simp [hj]
  exact hx _ (by rw [he]; exact hs)

theorem diff_insert (i : ι) (x : Terms ι R) {s : Finset ι} (hi : i ∉ s) :
    diff w x (insert i s) = w i * x s + diff w (cut i x) s := by
  rw [diff_apply,Finset.sum_insert hi,Finset.erase_insert hi,diff_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : i ≠ j := by rintro rfl; exact hi hj
  have hm : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert_of_ne hne,cut,ite_eq_right hm]

theorem diff_cut_at (i : ι) (x : Terms ι R) {s : Finset ι} (hi : i ∈ s) :
    diff w (cut i x) s = w i * x s := by
  rw [diff_apply,Finset.sum_eq_single_of_mem i hi]
  · rw [cut,ite_eq_right (Finset.notMem_erase _ _),Finset.insert_erase hi]
  intro j _ hj
  rw [cut,ite_eq_left (Finset.mem_erase.mpr ⟨hj.symm,hi⟩),mul_zero]

variable (two : ∀ a : R, a + a = 0)
include two

theorem diff_sq (w : ι → R) (x : Terms ι R) : diff w (diff w x) = 0 := by
  funext s
  change diff w (diff w x) s = 0
  induction s using Finset.induction_on generalizing x with
  | empty => rw [diff_apply,Finset.sum_empty]
  | @insert i s hi ih =>
    rw [diff_insert i _ hi,diff_apply w (cut i (diff w x))]
    have h (j : ι) (_ : j ∈ s) :
        w j * cut i (diff w x) (s.erase j) =
        w i * (w j * x (s.erase j)) + w j * diff w (cut i x) (s.erase j) := by
      have hm : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
      rw [cut,ite_eq_right hm,diff_insert i _ hm,mul_add,mul_left_comm (w j) (w i)]
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum]
    change w i * diff w x s + (w i * diff w x s + diff w (diff w (cut i x)) s) = 0
    rw [ih, add_zero, two]

theorem diff_cut (hz : diff w x = 0) (i : ι) (s : Finset ι) :
    diff w (cut i x) s = w i * x s := by
  by_cases hi : i ∈ s
  · exact diff_cut_at i x hi
  have h := diff_insert (w := w) i x hi
  rw [hz,Pi.zero_apply] at h
  exact add_left_cancel (h.symm.trans (two _).symm)

/-- An element of the ideal of the parameters annihilates Koszul
cohomology by an explicit homotopy. The homotopy does not disturb lower
levels of the filtration by the number of extra coordinates. -/
theorem annihilate (hx : Column (p+1) x) (hz : diff w x = 0) (hl : Low J c x)
    {a : R} (ha : a ∈ Ideal.span (w '' (J : Set ι))) :
    ∃ y, Column p y ∧ Low J c y ∧ ∀ s, diff w y s = a * x s := by
  change a ∈ Submodule.span R (w '' (J : Set ι)) at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,hi,rfl⟩ := ha
    exact ⟨cut i x,hx.cut i,hl.cut hi,diff_cut two hz i⟩
  | zero =>
    exact ⟨0,fun _ _ => rfl,fun _ _ => rfl,fun s => by rw [map_zero,Pi.zero_apply,zero_mul]⟩
  | add a b _ _ ha hb =>
    obtain ⟨y,hc,hl,hy⟩ := ha
    obtain ⟨z,hc',hl',hz⟩ := hb
    exact ⟨y+z,hc.add hc',hl.add hl',fun s => by rw [map_add,Pi.add_apply,hy,hz,add_mul]⟩
  | smul a b _ hb =>
    obtain ⟨y,hc,hl,hy⟩ := hb
    refine ⟨fun s => a * y s,fun s hs => by simp only [hc _ hs,mul_zero],
      fun s hs => by simp only [hl _ hs,mul_zero],?_⟩
    intro s
    rw [smul_eq_mul,mul_assoc,← hy,diff_apply,diff_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end CharTwo.Vertex.Stage
