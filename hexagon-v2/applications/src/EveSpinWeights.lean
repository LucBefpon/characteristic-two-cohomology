import EveSpinLift
import TFBridgeSignedVector

/-! The actual torus weights and the possible nonzero Lie weights.
Here and below o is the slot of weight +u, not the slot in the negative root vector. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}

def pm (b : Bool) (a : CharTwo.Lattice m) := if b then -a else a

def Axes (u : Fin n → CharTwo.Lattice m) : Prop :=
  ∀ i, ∃ y, ∀ j, pair (u j) y = if j = i then 2 else 0

def Pos (alt : Bool) (u : Fin n → CharTwo.Lattice m) (a : CharTwo.Lattice m) : Prop :=
  (alt = false ∧ ∃ i, a = u i) ∨ ∃ i j : Fin n, i < j ∧ ∃ b, a = u i + pm b (u j)

def Prefix (u : Fin n → CharTwo.Lattice m) (r : ℕ)
    (w : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice m) : Prop :=
  ∀ i, w (u i) = if i.val < r then -u i else u i

def Slots (π : G.Hom (special K n alt)) (T : G.Torus m) (o : Bool)
    (u : Fin n → CharTwo.Lattice m) : Prop :=
  ∀ t i b, (toMatrix (π.point (T.τ t))).mulVec (slot K alt i b) =
    (character (if b = o then u i else -u i) t).val • slot K alt i b

theorem Axes.ne (h : Axes u) (i : Fin n) : u i ≠ 0 := by
  obtain ⟨y,hy⟩ := h i
  intro e
  simpa [e] using hy i

theorem Pos.ne {a : CharTwo.Lattice m} (h : Pos alt u a) (h₂ : Axes u) : a ≠ 0 := by
  rcases h with ⟨-,i,rfl⟩|⟨i,j,ij,b,rfl⟩
  · exact h₂.ne _
  obtain ⟨y,hy⟩ := h₂ i
  intro e
  have := congrArg (fun x => pair x y) e
  cases b <;> simp [pm,add_pair,neg_pair,hy,ij.ne'] at this

def row (o : Bool) (u : Fin n → CharTwo.Lattice m) : Index n alt → CharTwo.Lattice m
  | .inr _ => 0
  | .inl j => if ((Sp.order n).symm j).2 = o then u ((Sp.order n).symm j).1
    else -u ((Sp.order n).symm j).1

theorem row_slot (u : Fin n → CharTwo.Lattice m) (i : Fin n) (b : Bool) :
    row (alt := alt) o u (.inl (Sp.place (i,b))) = if b = o then u i else -u i := by
  have e : (Sp.order n).symm (Sp.place (i,b)) = (i,b) := (Sp.order n).symm_apply_apply _
  rw [row,e]

theorem spec (z : G.Point K) (π : G.Hom (special K n alt)) :
    SO.Special (toMatrix (π.point z)) := (field_range _).mp ⟨_,rfl⟩

theorem Slots.diag (h : Slots π T o u) (t : TorusPoints K m) :
    toMatrix (π.point (T.τ t)) =
      Matrix.diagonal (fun j : Index n alt => (character (row o u j) t).val) := by
  ext i j
  rcases j with j | j
  · obtain ⟨⟨k,b⟩,rfl⟩ := (Sp.place_bijective n).2 j
    have he := h t k b
    rw [slot_letter,Matrix.mulVec_single_one] at he
    rw [Matrix.diagonal_apply]
    have q := congrFun he i
    by_cases e : i = .inl (Sp.place (k,b))
    · subst i
      simpa [row_slot] using q
    simpa [e,Pi.single_apply] using q
  rw [(spec (T.τ t) π).1.1.fixed,Matrix.one_apply,Matrix.diagonal_apply]
  split
  · subst i
    simp [row]
  rfl

omit [CharP K 2] in
theorem slot_ne (K : Type) [Field K] (alt : Bool) (i : Fin n) (b : Bool) : slot K alt i b ≠ 0 := by
  rw [slot_letter]
  intro h
  simpa using congrFun h (.inl (Sp.place (i,b)))

theorem opposite_entry {X : End n alt K} (h : SO.Lie X) (i : Fin n) (b : Bool) :
    X (.inl (Sp.place (i,!b))) (.inl (Sp.place (i,b))) = 0 := by
  have he (v : Space n alt K) : B v (X.mulVec v) = 0 := ((SO.lie_test _).mp h).2 _
  cases b
  · have q := he (E K alt i)
    rw [B_E,E,Matrix.mulVec_single_one] at q
    exact q
  have q := he (Clifford.F K alt i)
  rw [B_F,Clifford.F,Matrix.mulVec_single_one] at q
  exact q

variable [IsAlgClosed K]

theorem Slots.signs {u : Fin n → J.P} {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}
    (h : Slots π J.T o u) (hs : Swaps r (toMatrix (π.point g)))
    (hw : J.Implements g w.toLinearMap) : Prefix u r w := by
  intro i
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  have e := signed_slot hs hw t i o (h t i (turn r i o))
  rw [h] at e
  have q := slot_scalar i o e
  rw [CharTwo.Extension.OrbitGeometry.character_torusAct] at q
  apply ht
  cases o <;> by_cases hi : i.val < r <;> simpa [turn,hi] using q

theorem Slots.permutes {u : Fin n → J.P} {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}
    (h : Slots π J.T o u) (h₂ : Axes u) (hw : J.Implements g w.toLinearMap)
    (i : Fin n) : ∃ j b, w (u i) = pm b (u j) := by
  let x := (toMatrix (π.point g)).mulVec (slot K alt i o)
  have hx : x ≠ 0 := by
    intro e
    have he := congrArg (toMatrix (π.point g⁻¹)).mulVec e
    dsimp only [x] at he
    rw [Matrix.mulVec_mulVec,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one,
      Matrix.one_mulVec,Matrix.mulVec_zero] at he
    exact slot_ne K alt i o he
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have ee : w (u i) = row o u j := by
    by_contra hn
    obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
    obtain ⟨s,hs,hc⟩ := hw t
    have ht' : J.T.τ t * g = g * J.T.τ s := by rw [← hs,← mul_assoc,← mul_assoc,
      mul_inv_cancel,one_mul]
    have he : (toMatrix (π.point (J.T.τ t))).mulVec x = (character (w (u i)) t).val • x := by
      unfold x
      rw [Matrix.mulVec_mulVec,← map_mul,← map_mul,ht',map_mul,map_mul,
        ← Matrix.mulVec_mulVec,h,ite_eq_left rfl,Matrix.mulVec_smul]
      rw [show character (w (u i)) t = _ from hc (u i)]
    rw [h.diag] at he
    have q := congrFun he j
    rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at q
    exact ht (Units.ext (mul_right_cancel₀ hj q.symm))
  rcases j with j | j
  · obtain ⟨⟨k,b⟩,rfl⟩ := (Sp.place_bijective n).2 j
    rw [row_slot] at ee
    split at ee
    · exact ⟨k,false,ee⟩
    exact ⟨k,true,ee⟩
  exact False.elim (h₂.ne i (w.injective (ee.trans (map_zero w).symm)))

variable [Algebra.FiniteType K A]

theorem Slots.entry (h : Slots π T o u) (red : G.Reductive)
    {a : CharTwo.Lattice m} {x : G.lie} (hw : T.Weight a x)
    {i j : Index n alt} (hij : project π x i j ≠ 0) : a = row o u i - row o u j := by
  apply eq_sub_iff_add_eq.mpr
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  have e := project_mul red π (T.τ t) x
  rw [hw t,map_smul,h.diag] at e
  have q := congrArg (fun X => X i j) e
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul] at q
  apply ht
  rw [character_add]
  apply Units.ext
  apply mul_right_cancel₀ hij
  rw [Units.val_mul,mul_right_comm]
  exact q

theorem pair_shape {a x y : CharTwo.Lattice m} {i j : Fin n} (hij : i < j)
    (hx : x = u i ∨ x = -u i) (hy : y = u j ∨ y = -u j) (ha : a = x + y) :
    Pos alt u a ∨ Pos alt u (-a) := by
  subst a
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact Or.inl (.inr ⟨i,j,hij,false,rfl⟩)
  · exact Or.inl (.inr ⟨i,j,hij,true,rfl⟩)
  · exact Or.inr (.inr ⟨i,j,hij,true,by simp [pm,add_comm]⟩)
  exact Or.inr (.inr ⟨i,j,hij,false,by simp [pm,add_comm]⟩)

theorem Slots.shape (h : Slots π T o u) (red : G.Reductive) (hp : CentralIsogeny π)
    {a : CharTwo.Lattice m} (ha : a ≠ 0) {x : G.lie} (hx : x ≠ 0) (hw : T.Weight a x) :
    Pos alt u a ∨ Pos alt u (-a) := by
  have hX : project π x ≠ 0 := by
    intro e
    exact hp.tangent_ne_zero_of_weight ha hx hw
      ((project_injective (e.trans (map_zero (project π)).symm)).trans (map_zero _))
  have htest := (SO.lie_test _).mp (project_lie π x)
  obtain ⟨i,j,hij⟩ : ∃ i j, project π x i j ≠ 0 := by
    by_contra! no
    exact hX (Matrix.ext no)
  have e := h.entry red hw hij
  rcases j with j | j
  · obtain ⟨⟨k,b⟩,rfl⟩ := (Sp.place_bijective n).2 j
    rw [row_slot,sub_eq_add_neg] at e
    have hb : -(if b = o then u k else -u k) = u k ∨
        -(if b = o then u k else -u k) = -u k := by split <;> simp
    rcases i with i | i
    · obtain ⟨⟨l,c⟩,rfl⟩ := (Sp.place_bijective n).2 i
      rw [row_slot] at e
      have hc : (if c = o then u l else -u l) = u l ∨
          (if c = o then u l else -u l) = -u l := by split <;> simp
      rcases lt_trichotomy l k with hl|hl|hl
      · exact pair_shape hl hc hb e
      · subst l
        by_cases ec : c = b
        · subst c
          exact (ha (by simpa using e)).elim
        have eb : c = !b := by cases b <;> cases c <;> simp_all
        subst c
        exact (hij (opposite_entry (project_lie π x) k b)).elim
      exact pair_shape hl hb hc (e.trans (add_comm _ _))
    have hf : alt = false := by cases alt <;> [rfl; exact Fin.elim0 i]
    rw [row,zero_add] at e
    rcases hb with hb|hb
    · exact .inl (.inl ⟨hf,k,e.trans hb⟩)
    exact .inr (.inl ⟨hf,k,by rw [e,hb,neg_neg]⟩)
  exact (hij (htest.1 i j)).elim

#print axioms Slots.signs
#print axioms Slots.permutes
#print axioms Slots.shape
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
