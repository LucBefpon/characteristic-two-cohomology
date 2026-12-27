import CharTwo.BarFiniteYonedaArrows

/-!
# Splicing unsegmented rational sequences

The splice replaces the two maps adjacent to the common endpoint by
their composite. Every unsegmented sequence comes literally from a
string of finite short exact sequences. Only the images at the joins
are supplied in this conversion.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

variable {X X' M M' Y Y' Z : Rep G}
variable [Module.Finite K A]
attribute [local instance] FiniteGroup.dualFinite
local notation "ε" => Dual.augmentation G


namespace Long

def single (s : Row X Y) : Long X Y 0 :=
  ⟨s.M,s.i,.last s.p,s.mono,s.exact,s.epi⟩

namespace Tail

def join {M : Rep G} {p : ℕ} (t : Tail M Y p) (e : Long Y Z q) : Tail M Z (q+p+1) :=
  match t with
  | .last π => .more (e.i.comp π) e.tail
  | .more d r => .more d (join r e)

theorem toTail_join (t : Tail M Y p) (e : Long Y Z q) :
    (t.join e).toTail = t.toTail.join e.toLong := by
  induction t with
  | last => rfl
  | more d t ih => exact congrArg (Yoneda.Long.Tail.more d.linear) (ih e)

end Tail

def splice (e : Long X Y p) (d : Long Y Z q) : Long X Z (q+p+1) where
  M := e.M
  i := e.i
  tail := e.tail.join d
  inj := e.inj
  exact := by
    apply (Tail.exact_at _ _).mp
    rw [Tail.toTail_join]
    exact (e.toLong.splice d.toLong).exact
  rest := by
    apply (Tail.exact_iff _).mp
    rw [Tail.toTail_join]
    exact (e.toLong.splice d.toLong).rest

theorem toLong_splice (e : Long X Y p) (d : Long Y Z q) :
    (e.splice d).toLong = e.toLong.splice d.toLong := by
  unfold toLong
  unfold splice Yoneda.Long.splice
  congr 1
  exact e.tail.toTail_join d

theorem toFinite_splice (e : Long X Y p) (d : Long Y Z q) :
    (e.splice d).toFinite = e.toFinite.splice d.toFinite :=
  FiniteLong.ext (e.toLong_splice d)

end Long

namespace Seq

def flatten : {X Y : Rep G} → {n : ℕ} → Seq X Y n → Long X Y n
  | _,_,_,.one s => .single s
  | _,_,_,.cons s e => (Long.single s).splice e.flatten

theorem flatten_toLong (e : Seq X Y n) : e.flatten.toLong = e.toSeq.flatten := by
  induction e with
  | one => rfl
  | cons s e ih => rw [flatten,Long.toLong_splice,ih]; rfl

theorem flatten_splice (e : Seq X Y p) (d : Seq Y Z q) :
    (e.splice d).flatten = e.flatten.splice d.flatten := by
  induction e with
  | one => rfl
  | cons s e ih => rw [splice,flatten,ih]; rfl

theorem flatten_maps (e : Seq X Y n) (d : Seq X' Y' n) (a : Arrow X X') (b : Arrow Y Y') :
    e.flatten.Maps d.flatten a b ↔ e.Maps d a b := by
  rw [Long.maps_iff,flatten_toLong,flatten_toLong,Yoneda.Seq.flatten_maps,Seq.maps_iff]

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
      let W : Obj G.Dual := ⟨LinearMap.range d.linear⟩
      have hw : W.Finite := by
        let _ := M.finite
        refine Module.Finite.of_surjective d.linear.rangeRestrict ?_
        rintro ⟨_,x,rfl⟩
        exact ⟨x,rfl⟩
      let Z := Rep.ofObj G W hw
      let a : Arrow M Z := Arrow.ofLinear d.linear.rangeRestrict
      let b : Arrow Z N := Arrow.ofLinear (LinearMap.range d.linear).subtype
      let s : Row X Z := {
        M := M
        i := i
        p := a
        mono := hi
        epi := by
          rintro ⟨_,x,rfl⟩
          exact ⟨x,rfl⟩
        exact := by
          rw [he]
          apply Submodule.ext
          intro x
          exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩ }
      let r : Long Z Y n := {
        M := N
        i := b
        tail := t
        inj := Subtype.val_injective
        exact := by
          apply (Long.Tail.exact_at _ _).mp
          change LinearMap.range (LinearMap.range d.linear).subtype = _
          rw [Submodule.range_subtype]
          exact (t.exact_at d).mpr ht.1
        rest := ht.2 }
      obtain ⟨e,hr⟩ := ih r
      refine ⟨.cons s e,?_⟩
      rw [flatten,hr]
      rfl

end Seq

namespace Long

def cut (d : Long X Y n) : Seq X Y n := (Seq.flatten_surjective d).choose

theorem flatten_cut (d : Long X Y n) : d.cut.flatten = d := (Seq.flatten_surjective d).choose_spec

theorem cut_maps (e : Long X Y n) (d : Long X' Y' n) (a : Arrow X X') (b : Arrow Y Y') :
    e.cut.Maps d.cut a b ↔ e.Maps d a b := by
  rw [← Seq.flatten_maps,flatten_cut,flatten_cut]

end Long

end
end CharTwo.Bar.Yoneda.Rational
