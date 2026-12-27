import CharTwo.BarYonedaSequence

/-!
# Changes of the two endpoints

We use the literal pullback at the right and the quotient of the direct
sum by the graph with a minus sign at the left. These constructions give
the Yoneda products involving degree zero and the two steps of Baer sum.
-/
namespace CharTwo.Bar.Yoneda
noncomputable section
set_option autoImplicit false

variable {A : Type} [Ring A] {X X' Y Y' : Obj A} {n : ℕ}

namespace Short

variable (s : Short X Y) (b : Hom Y' Y) (a : Hom X X')

def fiber : Submodule A (s.M.V × Y'.V) where
  carrier := {m | s.p m.1 = b m.2}
  zero_mem' := (map_zero _).trans (map_zero _).symm
  add_mem' hx hy := (map_add _ _ _).trans ((congrArg₂ (·+·) hx hy).trans (map_add _ _ _).symm)
  smul_mem' c _ hx := (map_smul _ _ _).trans ((congrArg (c • ·) hx).trans (map_smul _ _ _).symm)

def pullback : Short X Y' where
  M := ⟨↥(s.fiber b)⟩
  i := (s.i.prod (0 : Hom X Y')).codRestrict (s.fiber b)
    (fun x => (s.zero x).trans (map_zero b).symm)
  p := (LinearMap.snd A s.M.V Y'.V).comp (s.fiber b).subtype
  inj := fun _ _ h => s.inj (congrArg (fun m : ↥(s.fiber b) => m.val.1) h)
  surj y := by
    obtain ⟨m,hm⟩ := s.surj (b y)
    exact ⟨⟨(m,y),hm⟩,rfl⟩
  exact := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr rfl
    · intro m hm
      have hz : m.val.2 = 0 := LinearMap.mem_ker.mp hm
      obtain ⟨x,hx⟩ := s.lift (m.property.trans ((congrArg b hz).trans (map_zero _)))
      exact ⟨x,Subtype.ext (Prod.ext hx hz.symm)⟩

theorem pullback_maps : (s.pullback b).Maps s LinearMap.id b :=
  ⟨(LinearMap.fst A s.M.V Y'.V).comp (s.fiber b).subtype,fun _ => rfl,fun m => m.property⟩

def graph : Submodule A (s.M.V × X'.V) := LinearMap.range (s.i.prod (-a))

def pushIn : X'.V →ₗ[A] (s.M.V × X'.V) ⧸ s.graph a :=
  (s.graph a).mkQ.comp (LinearMap.inr A s.M.V X'.V)

def pushOut : (s.M.V × X'.V) ⧸ s.graph a →ₗ[A] Y.V :=
  (s.graph a).liftQ (s.p.comp (LinearMap.fst A s.M.V X'.V)) (by
    rintro _ ⟨x,rfl⟩
    exact s.zero x)

theorem pushIn_injective : Function.Injective (s.pushIn a) := by
  intro x y h
  obtain ⟨t,ht⟩ := (Submodule.Quotient.eq (s.graph a) (x := (0,x)) (y := (0,y))).mp h
  have h₁ : s.i t = 0 - 0 := congrArg Prod.fst ht
  have h₂ : -(a t) = x - y := congrArg Prod.snd ht
  have hz : t = 0 := s.inj (h₁.trans ((sub_zero _).trans (map_zero _).symm))
  rw [hz,map_zero,neg_zero] at h₂
  exact sub_eq_zero.mp h₂.symm

def pushout : Short X' Y where
  M := ⟨(s.M.V × X'.V) ⧸ s.graph a⟩
  i := s.pushIn a
  p := s.pushOut a
  inj := s.pushIn_injective a
  surj y := by
    obtain ⟨m,hm⟩ := s.surj y
    exact ⟨(s.graph a).mkQ (m,0),hm⟩
  exact := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (map_zero s.p)
    · intro m hm
      obtain ⟨⟨x,y⟩,rfl⟩ := (s.graph a).mkQ_surjective m
      obtain ⟨u,rfl⟩ := s.lift (m := x) (LinearMap.mem_ker.mp hm)
      refine ⟨y + a u, Eq.symm ?_⟩
      apply (Submodule.Quotient.eq (s.graph a) (x := (s.i u,y)) (y := (0,y + a u))).mpr
      exact ⟨u,Prod.ext (sub_zero _).symm (show -(a u) = y-(y+a u) by abel)⟩

theorem pushout_maps : s.Maps (s.pushout a) a LinearMap.id := by
  refine ⟨(s.graph a).mkQ.comp (LinearMap.inl A s.M.V X'.V),?_,fun _ => rfl⟩
  intro x
  apply (Submodule.Quotient.eq (s.graph a) (x := (s.i x,0)) (y := (0,a x))).mpr
  exact ⟨x,Prod.ext (sub_zero _).symm (zero_sub _).symm⟩

end Short

namespace Seq

def pushout (e : Seq X Y n) (a : Hom X X') : Seq X' Y n :=
  match e with
  | .one s => .one (s.pushout a)
  | .cons s d => .cons (s.pushout a) d

theorem pushout_maps (e : Seq X Y n) (a : Hom X X') : e.Maps (e.pushout a) a LinearMap.id := by
  cases e with
  | one s => exact .one (s.pushout_maps a)
  | cons s d => exact .cons (s.pushout_maps a) d.maps_id

def pullback {X : Obj A} {n : ℕ} (e : Seq X Y n) (b : Hom Y' Y) : Seq X Y' n :=
  match e with
  | .one s => .one (s.pullback b)
  | .cons s d => .cons s (pullback d b)

theorem pullback_maps (e : Seq X Y n) (b : Hom Y' Y) :
    (e.pullback b).Maps e LinearMap.id b := by
  induction e with
  | one s => exact .one (s.pullback_maps b)
  | cons s d ih => exact .cons s.maps_id (ih b)

end Seq
end
end CharTwo.Bar.Yoneda
