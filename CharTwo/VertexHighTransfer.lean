import CharTwo.VertexChartMap

/-!
# Comparison of higher columns on a finite cover

Two systems of degree predicates are compared under the canonical map of
localized rings. A class in column at least two has a primitive in a
positive column. Thus the unequal augmentation terms never intervene.
-/

noncomputable section
namespace CharTwo.Vertex.Cover

set_option autoImplicit false
variable {R ι : Type} [CommRing R] [DecidableEq ι]

/-- The degree subspaces on the intersections of a cover. -/
abbrev Grades (r : ι → R) := ∀ s, ℤ → Chart r s → Prop

def Homogeneous (r : ι → R) (H : Grades r) (p : ℕ) (q : ℤ) (a : Family r) : Prop :=
  ∀ s, H s q (a s) ∧ (s.card ≠ p → a s = 0)

/-- Augmented Čech vanishing in column `p+1` and internal degree `q`. -/
def ExactAt (r : ι → R) (H : Grades r) (p : ℕ) (q : ℤ) : Prop :=
  ∀ a, Homogeneous r H (p+1) q a → coboundary r a = 0 →
    ∃ b, Homogeneous r H p q b ∧ a = coboundary r b

variable {r : ι → R} {H : Grades r} {J : Grades (images r)}
  {p : ℕ} {q : ℤ} {a b : Family r}

omit [DecidableEq ι] in
theorem Homogeneous.empty (h : Homogeneous r H (p+1) q a) : a ∅ = 0 :=
  (h ∅).2 (by simp)

theorem coboundary_empty (a : Family r) : coboundary r a ∅ = 0 := by
  rw [coboundary_apply,Finset.sum_empty]

/-- Positive-degree grading compatibility on all intersections. -/
structure Correspond (r : ι → R) (H : Grades r) (J : Grades (images r)) : Prop where
  zero (s q) : H s q 0
  preserve (s q x) : H s q x → J s q (forward r s x)
  reflect {s : Finset ι} (hs : s.Nonempty) (q x) : J s q (forward r s x) → H s q x

theorem Correspond.send (c : Correspond r H J) (ha : Homogeneous r H p q a) :
    Homogeneous (images r) J p q (push r a) := by
  intro s
  rw [push_apply]
  exact ⟨c.preserve _ _ _ (ha s).1,fun hn => by rw [(ha s).2 hn,map_zero]⟩

variable [Fintype ι]

theorem push_inj (ha : a ∅ = 0) (hb : b ∅ = 0) (he : push r a = push r b) :
    a = b := by
  funext s
  by_cases hs : s = ∅
  · subst s; rw [ha,hb]
  exact (forward_bijective r (Finset.nonempty_iff_ne_empty.mpr hs)).1 (congrFun he s)

theorem Correspond.lift (c : Correspond r H J) {f : Family (images r)}
    (hf : Homogeneous (images r) J (p+1) q f) :
    ∃ a, Homogeneous r H (p+1) q a ∧ push r a = f := by
  have entry (s : Finset ι) :
      ∃ x, H s q x ∧ (s.card ≠ p+1 → x = 0) ∧ forward r s x = f s := by
    by_cases hp : s.card = p+1
    · have hs := Finset.card_pos.mp (show 0 < s.card by omega)
      obtain ⟨x,hx⟩ := (forward_bijective r hs).2 (f s)
      exact ⟨x,c.reflect hs q x (by rw [hx]; exact (hf s).1),fun hn => (hn hp).elim,hx⟩
    exact ⟨0,c.zero _ _,fun _ => rfl,(map_zero _).trans ((hf s).2 hp).symm⟩
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice entry
  exact ⟨a,fun s => ⟨(ha s).1,(ha s).2.1⟩, funext fun s => (ha s).2.2⟩

theorem Correspond.higher (c : Correspond r H J) (p : ℕ) (q : ℤ) :
    ExactAt r H (p+1) q ↔ ExactAt (images r) J (p+1) q := by
  constructor
  · intro hu f hf hzero
    obtain ⟨a,ha,rfl⟩ := c.lift hf
    have hz : coboundary r a = 0 := by
      apply push_inj (coboundary_empty a) rfl
      rw [push_coboundary,hzero,map_zero]
    obtain ⟨b,hb,rfl⟩ := hu _ ha hz
    exact ⟨push r b,c.send hb,push_coboundary r b⟩
  intro hu a ha hzero
  have hz : coboundary (images r) (push r a) = 0 := by
    rw [← push_coboundary,hzero,map_zero]
  obtain ⟨f,hf,he⟩ := hu _ (c.send ha) hz
  obtain ⟨b,hb,rfl⟩ := c.lift hf
  exact ⟨b,hb,push_inj ha.empty (coboundary_empty b) (he.trans (push_coboundary r b).symm)⟩

end CharTwo.Vertex.Cover
