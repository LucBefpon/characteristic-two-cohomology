import CharTwo.BarYonedaWindow

/-!
# Comparison diagrams for long exact sequences

Diagrams can be pulled along morphisms of extensions and composed with
chain maps. Their final maps represent the same cohomology class for
every choice in the diagram. In particular splicing two short-exact
strings concatenates comparisons at the shared endpoint.
-/
namespace CharTwo.Bar.Yoneda.Seq
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (ε : A →ₐ[K] K) {X X' Y Y' W Z : Obj A} {p n m : ℕ}

inductive Rep : {X Y : Obj A} → {n : ℕ} → Seq X Y n → ℕ → ToI ε X → ToI ε Y → Prop where
  | one {X Y : Obj A} {s : Short X Y} {p : ℕ} {u : ToI ε X} {v : ToI ε Y}
      (h : s.Rep ε p u v) : Rep (.one s) p u v
  | cons {X W Y : Obj A} {n p : ℕ} {s : Short X W} {e : Seq W Y n}
      {u : ToI ε X} {b : ToI ε W} {v : ToI ε Y} (h : s.Rep ε p u b)
      (k : Rep e (p+1) b v) : Rep (.cons s e) p u v

variable {ε} {e : Seq X Y n} {u u' : ToI ε X} {v v' : ToI ε Y}

theorem Rep.pre {d : Seq X' Y' n} {a : Hom X X'} {b : Hom Y Y'}
    {u : ToI ε X'} {v : ToI ε Y'} (h : d.Rep ε p u v) (k : e.Maps d a b) :
    e.Rep ε p (u.comp a) (v.comp b) := by
  induction k generalizing p with
  | one k => cases h with | one h => exact .one (h.pre k)
  | cons k _ ih => cases h with | cons i j => exact .cons (i.pre k) (ih j)

theorem Rep.add (h : e.Rep ε p u v) (k : e.Rep ε p u' v') :
    e.Rep ε p (u+u') (v+v') := by
  induction h with
  | one h => cases k with | one k => exact .one (h.add k)
  | cons h _ ih => cases k with | cons i j => exact .cons (h.add i) (ih j)

theorem Rep.adjust (h : e.Rep ε p u v) (hd : Difference ε (p+n) v v') :
    e.Rep ε p u v' := by
  induction h with
  | one h => exact .one (h.adjust hd)
  | @cons _ _ _ n p _ _ _ _ _ h _ ih =>
    exact .cons h (ih (by rwa [show p+1+n=p+(n+1) by omega]))

theorem Rep.splice {d : Seq Y Z m} {w : ToI ε Z} (h : e.Rep ε p u v)
    (k : d.Rep ε (p+n+1) v w) : (e.splice d).Rep ε p u w := by
  induction h with
  | one h => exact .cons h k
  | @cons _ _ _ n p _ _ _ _ _ h _ ih =>
    exact .cons h (ih (by rwa [show p+1+n=p+(n+1) by omega]))

variable [CharP K 2]

theorem Rep.post (h : e.Rep ε p u v) (T : chainMaps ε) {q : ℕ} (hq : Raises ε T.val q) :
    e.Rep ε (q+p) (T.val.comp u) (T.val.comp v) := by
  induction h with
  | one h => exact .one (h.post T hq)
  | cons h _ ih => exact .cons (h.post T hq) ih

theorem Rep.right (h : e.Rep ε p u v) : Cocycle ε (p+n+1) v := by
  induction h with
  | one h => exact h.right
  | @cons _ _ _ n p _ _ _ _ _ _ _ ih =>
    rwa [show p+(n+1)=p+1+n by omega]

theorem represents (e : Seq X Y n) (hu : Cocycle ε p u) : ∃ v, e.Rep ε p u v := by
  induction e generalizing p with
  | one s =>
    obtain ⟨v,hv⟩ := s.represents hu
    exact ⟨v,.one hv⟩
  | cons s e ih =>
    obtain ⟨b,hb⟩ := s.represents hu
    obtain ⟨v,hv⟩ := ih hb.right
    exact ⟨v,.cons hb hv⟩

theorem Rep.compare' (h : e.Rep ε p u v) (k : e.Rep ε p u' v')
    (ha : u = u' ∨ ∃ q, p = q+1 ∧ Difference ε q u u') : Difference ε (p+n) v v' := by
  induction h with
  | one h => cases k with | one k => exact h.compare k ha
  | @cons _ _ _ n p _ _ _ _ _ h _ ih =>
    cases k with
    | cons i j =>
      rw [show p+(n+1)=p+1+n by omega]
      exact ih j (.inr ⟨p,rfl,h.compare i ha⟩)

theorem Rep.compare (h : e.Rep ε p u v) (k : e.Rep ε p u v') :
    Difference ε (p+n) v v' := h.compare' k (.inl rfl)

theorem same_rep {d : Seq X Y n} (h : e.Same d) (hu : Cocycle ε p u) :
    e.Rep ε p u v ↔ d.Rep ε p u v := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel e d h =>
    have hpre {w : ToI ε _} (hw : d.Rep ε p u w) : e.Rep ε p u w := hw.pre h
    refine ⟨fun he => ?_,hpre⟩
    obtain ⟨w,hw⟩ := d.represents hu
    exact hw.adjust ((hpre hw).compare he)

end
end CharTwo.Bar.Yoneda.Seq
