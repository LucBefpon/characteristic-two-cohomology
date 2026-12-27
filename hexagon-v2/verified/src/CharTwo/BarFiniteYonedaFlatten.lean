import CharTwo.BarFiniteYonedaLong

/-!
# Cutting a long sequence at its images

Forgetting the intermediate kernel objects is surjective on actual
sequences. It keeps every middle module and commutes with splice.
Every diagram between the resulting long sequences lifts to one on
the short rows by descent through the displayed epimorphisms.
-/

namespace CharTwo.Bar.Yoneda
noncomputable section
set_option autoImplicit false

variable {A : Type} [Ring A]
    {X X' Y Y' M M' N N' W W' Z : Obj A} {n p q : ℕ}


namespace Seq

def flatten : {X Y : Obj A} → {n : ℕ} → Seq X Y n → Long X Y n
  | _,_,_,.one s => .single s
  | _,_,_,.cons s e => (Long.single s).splice e.flatten

theorem flatten_splice (e : Seq X Y p) (d : Seq Y Z q) :
    (e.splice d).flatten = e.flatten.splice d.flatten := by
  induction e with
  | one => rfl
  | cons s e ih =>
    rw [splice,flatten,ih]
    rfl

theorem flatten_terms (e : Seq X Y n) : e.flatten.FiniteTerms ↔ e.FiniteTerms := by
  induction e with
  | one => rfl
  | cons s e ih =>
    change s.M.Finite ∧ e.flatten.FiniteTerms ↔ s.M.Finite ∧ e.FiniteTerms
    rw [ih]

theorem flatten_surjective : Function.Surjective (flatten (X := X) (Y := Y) (n := n)) := by
  intro e
  induction n generalizing X with
  | zero =>
    obtain ⟨M,i,t,hi,he,ht⟩ := e
    cases t with
    | last π => exact ⟨.one ⟨M,i,π,hi,ht,he⟩,rfl⟩
  | succ n ih =>
    obtain ⟨M,i,t,hi,he,ht⟩ := e
    cases t with
    | @more _ N _ _ d t =>
      let Z : Obj A := ⟨LinearMap.range d⟩
      let s : Short X Z := {
        M := M
        i := i
        p := d.rangeRestrict
        inj := hi
        surj := by
          rintro ⟨_,x,rfl⟩
          exact ⟨x,rfl⟩
        exact := by
          rw [he]
          apply Submodule.ext
          intro x
          exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩ }
      let r : Long Z Y n := {
        M := N
        i := (LinearMap.range d).subtype
        tail := t
        inj := Subtype.val_injective
        exact := by rw [Submodule.range_subtype]; exact ht.1
        rest := ht.2 }
      obtain ⟨e,hr⟩ := ih r
      refine ⟨.cons s e,?_⟩
      rw [flatten,hr]
      rfl

theorem Maps.flatten {e : Seq X Y n} {d : Seq X' Y' n} {a : Hom X X'} {b : Hom Y Y'}
    (h : e.Maps d a b) : e.flatten.Maps d.flatten a b := by
  induction h with
  | one h =>
    obtain ⟨f,hf,hp⟩ := h
    exact ⟨f,hf,.last hp⟩
  | cons h _ ih =>
    obtain ⟨f,hf,hp⟩ := h
    obtain ⟨g,hg,hk⟩ := ih
    exact ⟨f,hf,.more (fun x => (hg _).trans (congrArg _ (hp x).symm)) hk⟩

theorem flatten_maps (e : Seq X Y n) (d : Seq X' Y' n) (a : Hom X X') (b : Hom Y Y') :
    e.flatten.Maps d.flatten a b ↔ e.Maps d a b := by
  refine ⟨?_,Maps.flatten⟩
  induction e generalizing X' Y' with
  | one s =>
    cases d with
    | one t =>
      rintro ⟨f,hf,h⟩
      cases h with
      | last hp => exact .one ⟨f,hf,hp⟩
  | @cons X W Y n s e ih =>
    cases d with
    | @cons _ W' _ _ t d =>
      rintro ⟨f,hf,h⟩
      cases h with
      | @more _ _ _ _ _ _ _ _ _ _ _ _ g _ h k =>
        obtain ⟨b',hb'⟩ := s.descend (t.p.comp f) (fun x =>
          (congrArg t.p (hf x)).trans (t.zero (a x)))
        refine .cons (b := b') ⟨f,hf,fun m => (hb' m).symm⟩ (ih d b' b ⟨g,?_,k⟩)
        intro w
        obtain ⟨m,rfl⟩ := s.surj w
        exact (h m).trans (congrArg d.flatten.i (hb' m).symm)

theorem flatten_step (e d : Seq X Y n) : e.flatten.Step d.flatten ↔ e.Step d :=
  e.flatten_maps d _ _

end Seq

namespace Long

def cut (d : Long X Y n) : Seq X Y n := (Seq.flatten_surjective d).choose

theorem flatten_cut (d : Long X Y n) : d.cut.flatten = d := (Seq.flatten_surjective d).choose_spec

theorem cut_terms (d : Long X Y n) : d.cut.FiniteTerms ↔ d.FiniteTerms := by
  rw [← d.cut.flatten_terms,flatten_cut]

theorem cut_maps (e : Long X Y n) (d : Long X' Y' n) (a : Hom X X') (b : Hom Y Y') :
    e.cut.Maps d.cut a b ↔ e.Maps d a b := by
  rw [← Seq.flatten_maps,flatten_cut,flatten_cut]

theorem cut_step (e d : Long X Y n) : e.cut.Step d.cut ↔ e.Step d := e.cut_maps d _ _

end Long

end
end CharTwo.Bar.Yoneda
