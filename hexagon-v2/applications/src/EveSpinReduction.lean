import EveSpinWedge

/-! Products of even numbers of mirrors implement the reduction of a pair.
The isometry fixes the later H columns and all earlier hyperbolic slots. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

variable {n : ℕ} {alt : Bool} {K : Type} [Field K] [CharP K 2]
  {i j : Fin n} {a b w : Space n alt K}

omit [CharP K 2] in
theorem B_right (x y z : Space n alt K) : B x (y+z) = B x y + B x z := by
  rw [B_comm,B_add,B_comm y,B_comm z]

def slide (a b : Space n alt K) : End n alt K := mirror (a+b) 1 * mirror b 1

theorem slide_special (ha : form a = 0) (hb : form b = 1) (hab : B a b = 0) :
    SO.Special (slide a b) := by
  apply two_mirrors _ hb
  rw [q_add,ha,hb,hab,zero_add,add_zero]

theorem slide_apply (hab : B a b = 0) (x : Space n alt K) :
    (slide a b).mulVec x = x + B x a • b + (B x a + B x b) • a := by
  rw [slide,← Matrix.mulVec_mulVec,move,move,one_mul,one_mul,B_add,B_smul,B_right b,
    B_comm b a,hab,B_self,zero_add,mul_zero,add_zero,B_right,smul_add,
    add_smul (B x a) (B x b) b]
  have h := twice K (B x b • b)
  calc
    _ = x + B x a • b + (B x a + B x b) • a + (B x b • b + B x b • b) := by abel
    _ = _ := by rw [h,add_zero]

/-- For a null tail w, use a unit auxiliary vector b to split the move
into two slides. Only its action on the perpendicular of w is needed. -/
theorem double_slide (ha : form a = 0) (hb : form b = 1) (hab : B a b = 0)
    (hw : form w = 0) (haw : B a w = 0) (hbw : B b w = 0) :
    ∃ g : End n alt K, SO.Special g ∧
      ∀ x, B x w = 0 → g.mulVec x = x + B x a • w := by
  have hp : B a (b+w) = 0 := by rw [B_right,hab,haw,zero_add]
  have hq : form (b+w) = 1 := by rw [q_add,hb,hw,hbw,add_zero,add_zero]
  refine ⟨_,special_mul (slide_special ha hq hp) (slide_special ha hb hab),?_⟩
  intro x hx
  rw [← Matrix.mulVec_mulVec,slide_apply hab,slide_apply hp]
  have hba := (B_comm b a).trans hab
  simp only [B_right,B_add,B_smul,hx,hba,hab,B_self,hbw,haw,mul_zero,add_zero,
    smul_add]
  calc
    _ = x + B x a • w + (B x a • b + B x a • b) +
        ((B x a + B x b) • a + (B x a + B x b) • a) := by abel
    _ = _ := by rw [twice K,twice K,add_zero,add_zero]

/-- Send the first negative slot to Hᵢ+Hⱼ, Hⱼ to Hⱼ+w.
Both moves are special even in dimension four. -/
theorem pair_move (o : Bool) (hij : i ≠ j) (hw : form w = 0)
    (hi : ∀ b, B (slot K alt i b) w = 0) (hj : ∀ b, B (slot K alt j b) w = 0) :
    ∃ g : End n alt K, SO.Special g ∧
      g.mulVec (slot K alt i (!o)) = H K alt i + H K alt j ∧
      g.mulVec (H K alt j) = H K alt j + w ∧
      ∀ x, B x w = 0 → B x (slot K alt i o) = 0 → B x (slot K alt j o) = 0 →
        B x (H K alt j) = 0 → g.mulVec x = x := by
  have h₁ : B (slot K alt i o) (H K alt j) = 0 := by rw [B_comm,B_H_ne hij.symm]
  have h₂ : B (slot K alt j o) (H K alt i) = 0 := by rw [B_comm,B_H_ne hij]
  have hi' : B (H K alt i) w = 0 := by rw [H_slots i o,B_add,hi,hi,zero_add]
  have hj' : B (H K alt j) w = 0 := by rw [H_slots j o,B_add,hj,hj,zero_add]
  obtain ⟨u,hu,he⟩ := double_slide (q_slot _ _) (q_H _) h₂ hw (hj o) hi'
  refine ⟨_,special_mul (slide_special (q_slot _ _) (q_H _) h₁) hu,?_,?_,?_⟩
  · have h' : B (slot K alt i (!o)) (slot K alt i o) = 1 := (B_comm _ _).trans (B_same i o)
    rw [← Matrix.mulVec_mulVec,he _ (hi _),B_diff hij,zero_smul,add_zero,
      slide_apply h₁,h',B_comm (slot K alt i (!o)),B_H_ne hij.symm,add_zero,
      one_smul,one_smul,H_slots i o]
    abel
  · rw [← Matrix.mulVec_mulVec,he _ hj',B_H,one_smul,slide_apply h₁,B_add,
      B_H_ne hij.symm,B_comm w,hi,B_add,B_self,B_comm w,hj',zero_add,zero_add,
      zero_smul,add_zero,zero_smul,add_zero]
  intro x hx ha hb hc
  rw [← Matrix.mulVec_mulVec,he _ hx,hb,zero_smul,add_zero,slide_apply h₁,
    ha,hc,zero_add,zero_smul,add_zero,zero_smul,add_zero]

#print axioms double_slide
#print axioms pair_move
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end

/-! A common coordinate model for the two parities. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open Finset
variable {n r : ℕ} {alt : Bool} {K : Type} [Field K] [CharP K 2]
  {i j : Fin n} {s : Finset (Fin n)} {g : End n alt K}

def total (K : Type) [Field K] (alt : Bool) (s : Finset (Fin n)) :=
  ∑ i ∈ s, H K alt i

def tail (K : Type) [Field K] (alt : Bool) (s : Finset (Fin n)) :=
  total K alt s + (s.card : K) • rad K n alt

def dense (K : Type) [Field K] (alt : Bool) (s : Finset (Fin n)) :=
  atom (tail K alt s) (total K alt s) + ∑ i ∈ s, atom (H K alt i) (H K alt i)

omit [CharP K 2] in
theorem B_zero (x : Space n alt K) : B 0 x = 0 := by simp [B,SO.polar_eq]

omit [CharP K 2] in
theorem B_total (x : Space n alt K) (s : Finset (Fin n)) :
    B (total K alt s) x = ∑ i ∈ s, B (H K alt i) x := by
  unfold total
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,B_zero]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,B_add,ih]

theorem B_H_tail (i : Fin n) (s : Finset (Fin n)) :
    B (H K alt i) (tail K alt s) = 0 := by
  rw [B_comm,tail,B_add,B_total,B_smul,B_rad,mul_zero,add_zero]
  exact sum_eq_zero fun j _ => B_H_H _ _

omit [CharP K 2] in
theorem B_slot_tail (hi : i ∉ s) (o : Bool) : B (slot K alt i o) (tail K alt s) = 0 := by
  rw [B_comm,tail,B_add,B_total,B_smul,B_rad,mul_zero,add_zero]
  exact sum_eq_zero fun j hj => B_H_ne (by rintro rfl; contradiction) _

theorem cast_even (K : Type) [Field K] [CharP K 2] (he : Even r) : (r : K) = 0 := by
  obtain ⟨a,rfl⟩ := he
  rw [Nat.cast_add,CharTwo.add_self_eq_zero]

theorem q_total (s : Finset (Fin n)) : form (total K alt s) = (s.card : K) := by
  induction s using Finset.induction_on with
  | empty => simp [total,form,SO.quad]
  | insert i s hi ih =>
    have h : total K alt (insert i s) = H K alt i + total K alt s := sum_insert hi
    rw [h,q_add,q_H,ih,B_comm,B_total,sum_eq_zero (fun j _ => B_H_H _ _),add_zero,
      card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_comm]

theorem q_tail (he : alt = true → Even s.card) : form (tail K alt s) = 0 := by
  rw [tail,q_add,q_total,SO.form_smul,B_comm,B_smul,B_rad,mul_zero,add_zero]
  cases alt
  · have h : (s.card : K) ^ 2 = (s.card : K) := by
      rw [← frobenius_def]; exact map_natCast _ _
    rw [rad,q_Z,h,mul_one,CharTwo.add_self_eq_zero]
  rw [cast_even K (he rfl),zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add]

theorem atom_move (hg : SO.Special g) (x y : Space n alt K) :
    g * atom x y = atom (g.mulVec x) (g.mulVec y) * g := by
  have hp (v w) : B (g.mulVec v) (g.mulVec w) = B v w := hg.1.1.pair v w
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,atom_apply,atom_apply,
    Matrix.mulVec_smul,hp]

theorem dense_fixed (hg : SO.Special g) (hf : ∀ k ∈ s, g.mulVec (H K alt k) = H K alt k) :
    g * dense K alt s = dense K alt s * g := by
  have h : g.mulVec (total K alt s) = total K alt s := by
    change g.mulVecLin (∑ k ∈ s, H K alt k) = _
    rw [map_sum]
    exact sum_congr rfl hf
  rw [dense,mul_add,add_mul,atom_move hg,tail,Matrix.mulVec_add,Matrix.mulVec_smul,
    h,fix_rad hg,Finset.mul_sum,Finset.sum_mul]
  congr 1
  exact sum_congr rfl fun k hk => by rw [atom_move hg,hf k hk]

theorem dense_pair (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    dense K alt (insert i (insert j s)) =
      wedge (H K alt i + H K alt j) (H K alt j + tail K alt s) + dense K alt s := by
  have hi' : i ∉ insert j s := by simp [hij,hi]
  have hu : total K alt (insert i (insert j s)) = H K alt i + (H K alt j + total K alt s) := by
    rw [total,sum_insert hi',sum_insert hj]
    rfl
  have ht : tail K alt (insert i (insert j s)) = H K alt i + (H K alt j + tail K alt s) := by
    rw [tail,hu,card_insert_of_notMem hi',card_insert_of_notMem hj,Nat.cast_add,
      Nat.cast_add,add_assoc (s.card : K),CharTwo.add_self_eq_zero,add_zero,tail,
      add_assoc,add_assoc]
  have hr (x : Space n alt K) : atom x (tail K alt s) = atom x (total K alt s) := by
    apply Matrix.mulVec_injective
    funext v
    rw [atom_apply,atom_apply,tail,B_right,B_comm v (_ • _),B_smul,B_rad,mul_zero,add_zero]
  have hw : wedge (H K alt i + H K alt j) (H K alt j + tail K alt s) =
      wedge (H K alt i) (H K alt j) + wedge (H K alt i + H K alt j) (tail K alt s) := by
    rw [wedge_add,wedge_comm _ (H K alt j),wedge_add,wedge_self,add_zero,wedge_comm]
  let X := atom (H K alt i) (H K alt i)
  let Y := atom (H K alt j) (H K alt j)
  have hz (u : End n alt K) : u = u + ((X+X)+(Y+Y)) := by
    rw [twice K X,twice K Y,zero_add,add_zero]
  rw [hw,hz (wedge _ _ + wedge _ _ + dense _ _ _)]
  rw [dense,dense,ht,hu,sum_insert hi',sum_insert hj]
  simp only [wedge,atom_add,atom_add_right,hr,X,Y]
  abel

#print axioms q_tail
#print axioms dense_pair
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end

/-! A special isometry from the ordered wedge to the dense matrix. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open Finset
variable {n r : ℕ} {alt : Bool} {K : Type} [Field K] [CharP K 2]
  {i j : Fin n} {s : Finset (Fin n)}

theorem dense_single (i : Fin n) : dense K alt {i} = wedge (H K alt i) (rad K n alt) := by
  have hz : atom (H K alt i) (rad K n alt) = 0 := by
    apply Matrix.mulVec_injective
    funext x
    rw [atom_apply,B_comm,B_rad,zero_smul,Matrix.zero_mulVec]
  rw [dense,tail,total,sum_singleton,card_singleton,Nat.cast_one,one_smul,
    atom_add,sum_singleton,wedge,hz,zero_add,add_comm,← add_assoc,twice K,zero_add]

theorem blocks_dense (K : Type) [Field K] [CharP K 2] (o : Bool) (l : List (Fin n))
    (hd : l.Nodup) (hp : alt = true → Even l.length) :
    ∃ g : End n alt K, SO.Special g ∧ g * blocks K alt o l = dense K alt l.toFinset * g ∧
      ∀ k ∉ l, ∀ b, g.mulVec (slot K alt k b) = slot K alt k b := by
  induction l using List.twoStepInduction with
  | nil =>
    refine ⟨1,special_one,?_,fun _ _ _ => Matrix.one_mulVec _⟩
    have h : atom (0 : Space n alt K) 0 = 0 := by
      apply Matrix.mulVec_injective
      funext v
      rw [atom_apply,smul_zero,Matrix.zero_mulVec]
    simp [blocks,dense,tail,total,h]
  | singleton i =>
    have e : alt = false := Bool.eq_false_iff.mpr (fun he => by simpa using hp he)
    subst alt
    let z := rad K n false
    have hz (x) : B x z = 0 := (B_comm _ _).trans (B_rad _)
    let a := slot K false i o
    have hq : form (a + z) = 1 := by rw [q_add,hz,q_slot,zero_add,add_zero]; exact q_Z _
    have hg := odd_mirror hq
    have hi : (mirror (a+z) 1).mulVec (slot K false i (!o)) = H K false i + z := by
      rw [move,B_right,hz,add_zero,B_comm _ a,B_same,one_mul,one_smul,H_slots i o]
      unfold a
      abel
    refine ⟨_,hg,?_,fun k hk b => ?_⟩
    · rw [blocks,wedge_move hg,hi,fix_rad hg,List.toFinset_cons,List.toFinset_nil,
        insert_empty_eq,dense_single,wedge_comm (H _ _ _ + z),wedge_add,
        show z = rad K n false from rfl,wedge_self,add_zero,wedge_comm]
    have hne : k ≠ i := by simpa using hk
    rw [move,B_right,hz,B_diff hne,zero_add,mul_zero,zero_smul,add_zero]
  | cons_cons i j l ih _ =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hd
    obtain ⟨h₃,h₄⟩ := List.nodup_cons.mp h₂
    simp only [List.mem_cons,not_or] at h₁
    have hl : alt = true → Even l.length := by
      intro ha
      obtain ⟨u,hu⟩ := hp ha
      simp only [List.length_cons] at hu
      exact ⟨u-1,by omega⟩
    obtain ⟨f,hf,he,hfix⟩ := ih h₄ hl
    have hi : i ∉ l.toFinset := by simpa using h₁.2
    have hj : j ∉ l.toFinset := by simpa using h₃
    have hq := q_tail (K := K) (s := l.toFinset) (alt := alt)
      (fun ha => by rw [List.toFinset_card_of_nodup h₄]; exact hl ha)
    obtain ⟨g,hg,hgi,hgj,keep⟩ := pair_move o h₁.1 hq (B_slot_tail hi) (B_slot_tail hj)
    have hdg : g * dense K alt l.toFinset = dense K alt l.toFinset * g := by
      apply dense_fixed hg
      intro k hk
      exact keep _ (B_H_tail _ _) (B_H_ne (i := k) (j := i) (by rintro rfl; contradiction) _)
        (B_H_ne (i := k) (j := j) (by rintro rfl; contradiction) _) (B_H_H _ _)
    have hf' : f.mulVec (H K alt j) = H K alt j := by
      rw [H_slots j o,Matrix.mulVec_add,hfix _ h₃,hfix _ h₃]
    refine ⟨_,special_mul hg hf,?_,?_⟩
    · rw [blocks,List.toFinset_cons,List.toFinset_cons,dense_pair h₁.1 hi hj,mul_assoc,
        mul_add,wedge_move hf,hfix _ h₁.2,hf',he,mul_add,← mul_assoc,wedge_move hg,
        hgi,hgj,← mul_assoc g (dense _ _ _),hdg,add_mul,mul_assoc,mul_assoc]
    intro k hk b
    simp only [List.mem_cons,not_or] at hk
    rw [← Matrix.mulVec_mulVec,hfix k hk.2.2 b]
    exact keep _ (B_slot_tail (by simpa using hk.2.2) _)
      (B_diff hk.1 _ _) (B_diff hk.2.1 _ _) ((B_comm _ _).trans (B_H_ne (Ne.symm hk.2.1) _))

theorem reduce_printed (K : Type) [Field K] [CharP K 2] (hr : r ≤ n)
    (hp : alt = true → Even r) (o : Bool) :
    SO.Conjugate (blocks K alt o (indices n r)) (dense K alt (initial n r)) := by
  have h : (indices n r).Nodup := (indices_lt n r).imp (fun h => ne_of_lt h)
  obtain ⟨g,hg,he,_⟩ := blocks_dense K o (indices n r) h
    (fun ha => by rw [indices_length hr]; exact hp ha)
  rw [indices_set] at he
  exact ⟨g,hg,he⟩

#print axioms blocks_dense
#print axioms reduce_printed
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
