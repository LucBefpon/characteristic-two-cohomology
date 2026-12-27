import CharTwo.BarYonedaEndpoints

/-!
# Baer sum of explicit extensions

Take the termwise direct sum of two sequences, pull the right endpoint
back along the diagonal and push the left one out along addition.
-/
namespace CharTwo.Bar.Yoneda
noncomputable section
set_option autoImplicit false

variable {A : Type} [Ring A] {X X' Y Y' : Obj A} {n : ℕ}

namespace Obj

abbrev pair (X Y : Obj A) : Obj A := ⟨X.V × Y.V⟩

def fst (X Y : Obj A) : Hom (X.pair Y) X := LinearMap.fst A _ _
def snd (X Y : Obj A) : Hom (X.pair Y) Y := LinearMap.snd A _ _
def diagonal (X : Obj A) : Hom X (X.pair X) := LinearMap.id.prod LinearMap.id
def fold (X : Obj A) : Hom (X.pair X) X := X.fst X + X.snd X

end Obj

namespace Short
variable (s : Short X Y) (t : Short X' Y')

def pair : Short (X.pair X') (Y.pair Y') where
  M := s.M.pair t.M
  i := s.i.prodMap t.i
  p := s.p.prodMap t.p
  inj := fun _ _ he => Prod.ext (s.inj (congrArg Prod.fst he)) (t.inj (congrArg Prod.snd he))
  surj z := by
    obtain ⟨x,hx⟩ := s.surj z.1
    obtain ⟨y,hy⟩ := t.surj z.2
    exact ⟨(x,y),Prod.ext hx hy⟩
  exact := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      exact LinearMap.mem_ker.mpr (Prod.ext (s.zero z.1) (t.zero z.2))
    · intro z hz
      have h := LinearMap.mem_ker.mp hz
      obtain ⟨x,hx⟩ := s.lift (m := z.1) (congrArg Prod.fst h)
      obtain ⟨y,hy⟩ := t.lift (m := z.2) (congrArg Prod.snd h)
      exact ⟨(x,y),Prod.ext hx hy⟩

theorem pair_fst : (s.pair t).Maps s (X.fst X') (Y.fst Y') :=
  ⟨s.M.fst t.M,fun _ => rfl,fun _ => rfl⟩

theorem pair_snd : (s.pair t).Maps t (X.snd X') (Y.snd Y') :=
  ⟨s.M.snd t.M,fun _ => rfl,fun _ => rfl⟩

end Short

namespace Seq

def pair {X X' : Obj A} {n : ℕ} (s : Seq X Y n) (t : Seq X' Y' n) :
    Seq (X.pair X') (Y.pair Y') n :=
  match s,t with
  | .one s,.one t => .one (s.pair t)
  | .cons s e,.cons t d => .cons (s.pair t) (pair e d)

theorem pair_fst (e : Seq X Y n) (d : Seq X' Y' n) :
    (e.pair d).Maps e (X.fst X') (Y.fst Y') := by
  induction e generalizing X' with
  | one s => cases d with | one t => exact .one (s.pair_fst t)
  | cons s e ih => cases d with | cons t d => exact .cons (s.pair_fst t) (ih d)

theorem pair_snd (e : Seq X Y n) (d : Seq X' Y' n) :
    (e.pair d).Maps d (X.snd X') (Y.snd Y') := by
  induction e generalizing X' with
  | one s => cases d with | one t => exact .one (s.pair_snd t)
  | cons s e ih => cases d with | cons t d => exact .cons (s.pair_snd t) (ih d)

def common (e d : Seq X Y n) : Seq (X.pair X) Y n := (e.pair d).pullback Y.diagonal

theorem common_fst (e d : Seq X Y n) : (e.common d).Maps e (X.fst X) LinearMap.id :=
  (e.pair_fst d).comp ((e.pair d).pullback_maps Y.diagonal)

theorem common_snd (e d : Seq X Y n) : (e.common d).Maps d (X.snd X) LinearMap.id :=
  (e.pair_snd d).comp ((e.pair d).pullback_maps Y.diagonal)

def baer (e d : Seq X Y n) : Seq X Y n := (e.common d).pushout X.fold

theorem common_fold (e d : Seq X Y n) : (e.common d).Maps (e.baer d) X.fold LinearMap.id :=
  (e.common d).pushout_maps X.fold

end Seq
end
end CharTwo.Bar.Yoneda
