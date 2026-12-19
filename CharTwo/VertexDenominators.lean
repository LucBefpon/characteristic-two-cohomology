import CharTwo.VertexRedundant
import CharTwo.VertexHighTransfer
import Mathlib.Tactic.Ring

/-!
# Passing between Koszul stages and Čech classes

The defining functions `r i` have degree two. A common **even** power of
all denominators suffices, allowing the polynomial stages below to reuse
the Laurent expansions on square powers. Vanishing in a localization
is detected after increasing the exponent. No regularity of a defining
function is required.
-/

noncomputable section
namespace CharTwo.Vertex.Stage
open Cover

set_option autoImplicit false
variable {ι R : Type} [CommRing R]

/-- Degree rules on the coefficient ring. -/
structure DegreeRules (r : ι → R) (H : ℤ → R → Prop) : Prop where
  zero (q) : H q 0
  one : H 0 1
  mul {p q x y} : H p x → H q y → H (p+q) (x*y)
  coord (i) : H 2 (r i)

variable {r : ι → R} {H : ℤ → R → Prop} {q : ℤ} {p m n : ℕ}
  {x y : Terms ι R} {a b : Family r}

theorem DegreeRules.prod (h : DegreeRules r H) (s : Finset ι) :
    H (2 * (s.card : ℤ)) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
        show 2 * ((s.card+1 : ℕ) : ℤ) = 2 + 2 * (s.card : ℤ) by omega]
    exact h.mul (h.coord i) ih

theorem DegreeRules.power (h : DegreeRules r H) (s : Finset ι) (m : ℕ) :
    H (2 * (m : ℤ) * s.card) ((∏ i ∈ s, r i)^m) := by
  induction m with
  | zero => simpa using h.one
  | succ m ih =>
    rw [pow_succ,show 2 * ((m+1 : ℕ) : ℤ) * s.card =
      2 * (m : ℤ) * s.card + 2 * s.card by push_cast; ring]
    exact h.mul ih (h.prod s)

/-- A homogeneous fraction with denominator exactly the indicated power. -/
def Fraction (r : ι → R) (H : ℤ → R → Prop) (s : Finset ι)
    (q : ℤ) (z : Chart r s) (m : ℕ) : Prop :=
  ∃ b, H (q + 2*(m : ℤ)*s.card) b ∧ z * loc r s (∏ i ∈ s, r i)^m = loc r s b

/-- Homogeneity in the localization. -/
def ChartDegree (r : ι → R) (H : ℤ → R → Prop) : Grades r :=
  fun s q z => ∃ m, Fraction r H s q z m

theorem Fraction.raise (h : DegreeRules r H) {s : Finset ι} {z : Chart r s}
    (hz : Fraction r H s q z m) (hle : m ≤ n) : Fraction r H s q z n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨b,hb,he⟩ := hz
  refine ⟨b * (∏ i ∈ s, r i)^k,?_,?_⟩
  · rw [show q + 2 * ((m+k : ℕ) : ℤ) * s.card =
        (q + 2 * (m : ℤ) * s.card) + 2 * (k : ℤ) * s.card by push_cast; ring]
    exact h.mul hb (h.power s k)
  rw [pow_add,← mul_assoc,he,map_mul,map_pow]

/-- A common even-denominator representation, with no degree constraint. -/
def Represents (r : ι → R) (m : ℕ) (x : Terms ι R) (a : Family r) : Prop :=
  ∀ s, a s * loc r s (∏ i ∈ s, r i)^(2*m) = loc r s (x s)

/-- Homogeneity of numerators at an even-denominator stage. -/
def StageDegree (H : ℤ → R → Prop) (m : ℕ) (q : ℤ) (x : Terms ι R) : Prop :=
  ∀ s, H (q + 2 * ((2*m : ℕ) : ℤ) * s.card) (x s)

theorem Represents.unique (h : Represents r m x a) (h' : Represents r m x b) : a = b :=
  funext fun s => ((chart_unit r s).pow _).mul_right_cancel ((h s).trans (h' s).symm)

theorem Represents.exists_cochain (r : ι → R) (m : ℕ) (x : Terms ι R) :
    ∃ a, Represents r m x a := by
  have entry (s : Finset ι) :
      ∃ z, z * loc r s (∏ i ∈ s, r i)^(2*m) = loc r s (x s) := by
    obtain ⟨u,hu⟩ := (chart_unit r s).pow (2*m)
    refine ⟨loc r s (x s) * (↑u⁻¹ : Chart r s),?_⟩
    rw [← hu,mul_assoc,Units.inv_mul,mul_one]
  exact Classical.axiomOfChoice entry

theorem Represents.column (h : Represents r m x a) (hx : Column p x)
    (s : Finset ι) (hs : s.card ≠ p) : a s = 0 := by
  apply ((chart_unit r s).pow (2*m)).mul_left_eq_zero.mp
  rw [h s,hx s hs,map_zero]

theorem scale_entry (r : ι → R) (m : ℕ) (x : Terms ι R) (s : Finset ι) :
    scale (powers r m) x s = (∏ i ∈ s, r i) ^ (2*m) * x s := by
  simp only [scale_apply,powers,Finset.prod_pow]

theorem Represents.scaled (h : Represents r m x a) (n : ℕ) :
    Represents r (m+n) (scale (powers r n) x) a := by
  intro s
  rw [Nat.mul_add,pow_add,← mul_assoc,h s,scale_entry,map_mul,map_pow,mul_comm]

theorem StageDegree.scaled (h : DegreeRules r H) (hx : StageDegree H m q x) (n : ℕ) :
    StageDegree H (m+n) q (scale (powers r n) x) := by
  intro s
  rw [scale_entry,show q + 2 * ((2*(m+n) : ℕ) : ℤ) * s.card =
      2 * ((2*n : ℕ) : ℤ) * s.card + (q + 2 * ((2*m : ℕ) : ℤ) * s.card) by push_cast; ring]
  exact h.mul (h.power s _) (hx s)

variable [DecidableEq ι]

theorem Represents.d (h : Represents r m x a) :
    Represents r m (diff (powers r m) x) (coboundary r a) := by
  intro s
  rw [coboundary_apply,Finset.sum_mul,diff_apply,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := congrArg (Cover.change r (Finset.erase_subset i s)) (h (s.erase i))
  rw [map_mul,map_pow,change_loc,change_loc] at he
  have hp : loc r s (∏ i ∈ s, r i) = loc r s (r i) * loc r s (∏ j ∈ s.erase i, r j) := by
    rw [← map_mul,Finset.mul_prod_erase s r hi]
  rw [hp,mul_pow,mul_left_comm,he,powers,map_mul,map_pow]

variable [Fintype ι]

omit [DecidableEq ι] in
theorem uniform (h : DegreeRules r H) (ha : Homogeneous r (ChartDegree r H) p q a) :
    ∃ m x, Column p x ∧ StageDegree H m q x ∧ Represents r m x a := by
  classical
  obtain ⟨e,he⟩ := Classical.axiomOfChoice (fun s => (ha s).1)
  let m := Finset.univ.sup e
  have data' (s : Finset ι) : ∃ z, (s.card ≠ p → z = 0) ∧
      H (q + 2 * ((2*m : ℕ) : ℤ)*s.card) z ∧
      a s * loc r s (∏ i ∈ s, r i)^(2*m) = loc r s z := by
    by_cases hs : s.card = p
    · have hm : e s ≤ m := Finset.le_sup (f := e) (Finset.mem_univ s)
      obtain ⟨z,hz⟩ := (he s).raise h (n := 2*m) (by omega)
      exact ⟨z,fun hn => (hn hs).elim,hz⟩
    exact ⟨0,fun _ => rfl,h.zero _,by rw [(ha s).2 hs,zero_mul,map_zero]⟩
  obtain ⟨x,hx⟩ := Classical.axiomOfChoice data'
  exact ⟨m,x,fun s => (hx s).1,fun s => (hx s).2.1,fun s => (hx s).2.2⟩

omit [DecidableEq ι] in
theorem Represents.killed (h : Represents r m x 0) : ∃ n, scale (powers r n) x = 0 := by
  have hloc (s : Finset ι) : loc r s (x s) = 0 := (h s).symm.trans (zero_mul _)
  obtain ⟨e,he⟩ := Classical.axiomOfChoice fun s => (zero_iff r s _).mp (hloc s)
  let n := Finset.univ.sup e
  refine ⟨n,?_⟩
  funext s
  rw [scale_entry,Pi.zero_apply]
  have hn : e s ≤ n := Finset.le_sup (f := e) (Finset.mem_univ s)
  exact pow_mul_eq_zero_of_le (by omega) (he s)

/-- A Čech cocycle admits a closed Koszul numerator at some finite stage. -/
theorem lift_cocycle (h : DegreeRules r H) (ha : Homogeneous r (ChartDegree r H) p q a)
    (hz : coboundary r a = 0) :
    ∃ m x, Column p x ∧ StageDegree H m q x ∧ Represents r m x a ∧
      diff (powers r m) x = 0 := by
  obtain ⟨m,x,hx,hd,hr⟩ := uniform h ha
  have he := hr.d
  rw [hz] at he
  obtain ⟨n,hn⟩ := he.killed
  exact ⟨m+n,_,hx.scaled _,hd.scaled h n,hr.scaled n,by rw [← scale_diff_powers,hn]⟩

/-- The unrestricted primitive is enough. On the localized polynomial
cohomology complex its homogeneous part can then be taken. -/
theorem solve (two : ∀ x : R, x+x=0) (h : DegreeRules r H) {J : Finset ι}
    (hr : Redundant r J) (ha : Homogeneous r (ChartDegree r H) (p+1) q a)
    (hz : coboundary r a = 0)
    (core : ∀ m x, Column (p+1) x → StageDegree H m q x → diff (powers r m) x = 0 →
      ∃ y, Column p y ∧ ∀ s ⊆ J, x s = diff (powers r m) y s) :
    ∃ b, (∀ s : Finset ι, s.card ≠ p → b s = 0) ∧ a = coboundary r b := by
  obtain ⟨m,x,hx,hd,hrep,hclosed⟩ := lift_cocycle h ha hz
  obtain ⟨n,y,hy,he⟩ := of_core two hr hx hclosed (core m x hx hd hclosed)
  obtain ⟨b,hb⟩ := Represents.exists_cochain r (m+n) y
  have hm := hrep.scaled n
  rw [he] at hm
  exact ⟨b,hb.column hy,hm.unique hb.d⟩

end CharTwo.Vertex.Stage
