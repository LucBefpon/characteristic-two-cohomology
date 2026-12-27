import Frontier.LiftOrders
import Mathlib.Tactic.Abel

/-! # Lifting by finite order corrections -/
namespace Frontier.Lift.Orders
set_option autoImplicit false

variable {P : Type} [AddCommGroup P] {X : Orders P} {n : ℕ} {x : P}

theorem splitD (X : Orders P) (p : P) : X.D p = X.d₀ p + X.d₁ p := rfl

theorem hit_actual (g : X.Good) (h : X.Hit n x) : X.Actual n x := by
  obtain ⟨hx,p,hp⟩ := h
  exact ⟨hx, X.D p - x, hp, by rw [add_sub_cancel, g.square]⟩

theorem actual_cycle (g : X.Good) (h : X.Actual n x) : X.Cycle n x := by
  obtain ⟨hx,t,ht,hx'⟩ := h
  rw [map_add,splitD X x] at hx'
  have e : X.d₀ x = 0 := by
    apply g.unique (g.first n hx)
    have k := (X.F (n+1)).sub_mem ((X.F (n+1)).sub_mem
        (show X.d₀ x + X.d₁ x + X.D t ∈ X.F (n+1) from
          hx'.symm ▸ (X.F (n+1)).zero_mem) (g.stable _ ht)) (g.inside _ (g.second _ hx))
    rwa [add_sub_cancel_right,add_sub_cancel_right] at k
  obtain ⟨y,hy,hr⟩ := g.symbol ht
  have eq : X.d₁ x + X.d₀ y = 0 := by
    apply g.unique ((X.H (n+1)).add_mem (g.second n hx) (g.first _ hy))
    rw [e, zero_add] at hx'
    have k := (X.F (n+2)).sub_mem ((X.F (n+2)).sub_mem
        (show X.d₁ x + X.D t ∈ X.F (n+2) from
          hx'.symm ▸ (X.F (n+2)).zero_mem) (g.stable _ hr)) (g.inside _ (g.second _ hy))
    rw [map_sub,splitD X y] at k
    convert k using 1
    abel
  refine ⟨hx,e,-y,(X.H _).neg_mem hy,?_⟩
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left eq

theorem early_change (g : X.Good) (h : X.Early n x) :
    ∃ p ∈ X.F (n-1), X.D p - x ∈ X.F (n+1) := by
  obtain ⟨c,hc,e,he,_,ez,hex⟩ := h
  refine ⟨c + e,(X.F _).add_mem (g.dec (Nat.sub_le n 1) (g.inside _ hc))
    (g.inside _ he),?_⟩
  rw [map_add,splitD X c,splitD X e,ez,zero_add,hex]
  convert g.inside _ (g.second n hc) using 1
  abel

theorem early_hit (g : X.Good) (hx : x ∈ X.H n) (h : X.Early n x) : X.Hit n x := by
  obtain ⟨p,_,hp⟩ := early_change g h
  exact ⟨hx,p,hp⟩

theorem start (g : X.Good) (h : X.Cycle n x) :
    ∃ t ∈ X.F (n+1), X.D (x+t) ∈ X.F (n+2) := by
  obtain ⟨_,e,y,hy,he⟩ := h
  refine ⟨-y,(X.F _).neg_mem (g.inside _ hy),?_⟩
  rw [map_add,map_neg,splitD X x,splitD X y,e,zero_add,he]
  convert (X.F _).neg_mem (g.inside _ (g.second _ hy)) using 1
  abel

variable (g : X.Good) (van : ∀ j z, X.Hit j z → X.Early j z)
include g van

theorem raise_order {j : ℕ} (h : n+2 ≤ j) {p : P} (hp : X.D p ∈ X.F j) :
    ∃ z ∈ X.F (n+1), X.D (p-z) ∈ X.F (j+1) := by
  obtain ⟨y,hy,hr⟩ := g.symbol hp
  have hb := van j y ⟨hy,p,hr⟩
  obtain ⟨z,hz,hz'⟩ := early_change g hb
  refine ⟨z,g.dec (show n+1 ≤ j-1 by omega) hz,?_⟩
  rw [map_sub]
  convert (X.F (j+1)).sub_mem hr hz' using 1
  abel

theorem approximate (h : X.Cycle n x) (steps : ℕ) :
    ∃ t ∈ X.F (n+1), X.D (x+t) ∈ X.F (n+2+steps) := by
  induction steps with
  | zero => exact start g h
  | succ i ih =>
    obtain ⟨t,ht,ht'⟩ := ih
    obtain ⟨z,hz,hz'⟩ := raise_order g van (Nat.le_add_right (n+2) i) ht'
    exact ⟨t-z,(X.F _).sub_mem ht hz, by rw [← add_sub_assoc]; exact hz'⟩

theorem actual_of_cycle (h : X.Cycle n x) : X.Actual n x := by
  obtain ⟨m,hm⟩ := g.deep (n+1)
  obtain ⟨t,ht,ht'⟩ := approximate g van h m
  obtain ⟨z,hz,hz'⟩ := hm (x+t) (g.dec (Nat.le_add_left m (n+2)) ht')
  refine ⟨h.1,t-z,(X.F _).sub_mem ht hz,?_⟩
  rw [← add_sub_assoc,map_sub,hz',sub_self]

end Frontier.Lift.Orders
