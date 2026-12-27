import SpinCliffordMirror

/-!
# Generating isometries by symmetries in characteristic two

A move fixes any specified set of vectors with matching pairings. The
second half of a hyperbolic pair requires a separate bridge because its
pairing with the first vector must stay one.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} {alt : Bool} {R : Type} [CommRing R]

inductive Chain : End n alt R → Prop
  | one : Chain 1
  | step {g : End n alt R} (v : Space n alt R) (hv : form v = 1) :
    Chain g → Chain (mirror v 1 * g)

theorem Chain.mul {g k : End n alt R} (h : Chain g) (t : Chain k) : Chain (g*k) := by
  induction h with
  | one => rwa [one_mul]
  | step v hv _ ih => rw [mul_assoc]; exact .step v hv ih

theorem Chain.cancel [CharP R 2] {g k : End n alt R} (h : Chain g) (t : Chain (g*k)) :
    Chain k := by
  induction h with
  | one => rwa [one_mul] at t
  | step v hv _ ih =>
    apply ih
    have e := Chain.step v hv t
    rwa [← mul_assoc,← mul_assoc,mirror_square,one_mul] at e

theorem Chain.orthogonal [CharP R 2] {g : End n alt R} (h : Chain g) : SO.Orthogonal g := by
  induction h with
  | one => exact (Realizes.one (n := n) (alt := alt) (R := R)).orthogonal
  | step v hv _ ih => exact Isom.product (mirror_realizes v hv).orthogonal ih

variable {K : Type} [Field K] [CharP K 2] {x y u v : Space n alt K} {S : Set (Space n alt K)}

def Move (S : Set (Space n alt K)) (x y : Space n alt K) : Prop :=
  ∃ g : End n alt K, Chain g ∧ g.mulVec x = y ∧ ∀ z ∈ S, g.mulVec z = z

omit [CharP K 2] in
theorem Move.same (S : Set (Space n alt K)) (x : Space n alt K) : Move S x x :=
  ⟨1,.one,Matrix.one_mulVec _,fun z _ => Matrix.one_mulVec z⟩

omit [CharP K 2] in
theorem Move.trans (h : Move S x u) (k : Move S u y) : Move S x y := by
  obtain ⟨g,hg,he,hf⟩ := h
  obtain ⟨d,hd,ha,hb⟩ := k
  exact ⟨d*g,hd.mul hg,by rw [← Matrix.mulVec_mulVec,he,ha],
    fun z hz => by rw [← Matrix.mulVec_mulVec,hf _ hz,hb _ hz]⟩

variable [IsAlgClosed K]

theorem move_direct (hx : form x = 0) (hy : form y = 0) (h : B x y ≠ 0)
    (he : ∀ z ∈ S, B x z = B y z) : Move S x y := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (B x y)⁻¹ (by decide : 0 < 2)
  let v := a • (x+y)
  have hv : form v = 1 := by
    rw [show v = a • (x+y) from rfl,SO.form_smul,q_add,hx,hy,zero_add,zero_add,ha,inv_mul_cancel₀ h]
  refine ⟨mirror v 1,by simpa only [mul_one] using Chain.step v hv .one,?_,?_⟩
  · rw [move,one_mul,B_comm]
    simp only [v,B_smul,B_add,B_self,zero_add,B_comm y x,smul_smul]
    rw [mul_right_comm,← sq,ha,inv_mul_cancel₀ h,one_smul,← add_assoc,twice K,zero_add]
  intro z hz
  rw [move,one_mul,B_comm]
  simp only [v,B_smul,B_add,he z hz,twice K,mul_zero,zero_smul,add_zero]

theorem move_first (hx : form x = 0) (hy : form y = 0)
    (hu : B u x = 1) (hv : B v y = 1)
    (hp : ∀ z ∈ S, B x z = 0 ∧ B y z = 0 ∧ B u z = 0 ∧ B v z = 0) :
    Move S x y := by
  by_cases h : B x y = 0
  swap
  · exact move_direct hx hy h (fun z hz => (hp z hz).1.trans (hp z hz).2.1.symm)
  have ha : ∃ a : Space n alt K, B a x ≠ 0 ∧ B a y ≠ 0 ∧ ∀ z ∈ S, B a z = 0 := by
    by_cases e : B u y = 0
    swap
    · exact ⟨u,by rw [hu]; exact one_ne_zero,e,fun z hz => (hp z hz).2.2.1⟩
    by_cases d : B v x = 0
    swap
    · exact ⟨v,d,by rw [hv]; exact one_ne_zero,fun z hz => (hp z hz).2.2.2⟩
    refine ⟨u+v,?_,?_,fun z hz => ?_⟩
    · rw [B_add,hu,d,add_zero]; exact one_ne_zero
    · rw [B_add,e,hv,zero_add]; exact one_ne_zero
    rw [B_add,(hp z hz).2.2.1,(hp z hz).2.2.2,add_zero]
  obtain ⟨a,ha,hb,hc⟩ := ha
  let b := (form a / B a x) • x + a
  have hq : form b = 0 := by
    unfold b
    rw [q_add,SO.form_smul,hx,mul_zero,zero_add,B_smul,B_comm x a,div_mul_cancel₀ _ ha,twice K]
  have h₁ : B x b ≠ 0 := by
    rw [B_comm]
    unfold b
    rwa [B_add,B_smul,B_self,mul_zero,zero_add]
  have h₂ : B b y ≠ 0 := by unfold b; rwa [B_add,B_smul,h,mul_zero,zero_add]
  have h₀ (z) (hz : z ∈ S) : B b z = 0 := by
    unfold b
    rw [B_add,B_smul,(hp z hz).1,hc _ hz,mul_zero,zero_add]
  exact (move_direct hx hq h₁ (fun z hz => (hp z hz).1.trans (h₀ z hz).symm)).trans
    (move_direct hq hy h₂ (fun z hz => (h₀ z hz).trans (hp z hz).2.1.symm))

theorem move_second (hx : form x = 0) (hy : form y = 0) (hu : form u = 0)
    (hux : B u x = 1) (huy : B u y = 1) (hv : form v = 1) (hvu : B v u = 0)
    (hvy : B v y = 0)
    (hp : ∀ z ∈ S, B x z = B y z ∧ B u z = 0 ∧ B v z = 0) :
    Move S x y := by
  by_cases h : B x y = 0
  swap
  · exact move_direct hx hy h (fun z hz => (hp _ hz).1)
  classical
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ({0,B v x} : Finset K)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
  let b := a^2 • u + a • v + y
  have hb : form b = 0 := by
    unfold b
    rw [q_add,q_add,SO.form_smul,SO.form_smul,hu,hv,hy,B_comm (_ • u) (_ • v),
      B_smul,B_comm v _,B_smul,B_comm u v,hvu,B_add,B_smul,B_smul,huy,hvy]
    simp [twice K]
  have hc : B x b ≠ 0 := by
    rw [B_comm]
    unfold b
    rw [B_add,B_add,B_smul,B_smul,hux,B_comm y x,h,add_zero,mul_one,sq,← mul_add]
    exact mul_ne_zero ha.1 (fun e => ha.2 (add_right_cancel (e.trans (twice K _).symm)))
  have hd : B b y ≠ 0 := by
    unfold b
    rw [B_add,B_add,B_smul,B_smul,huy,hvy,B_self,mul_zero,add_zero,add_zero,mul_one]
    exact pow_ne_zero _ ha.1
  have he (z) (hz : z ∈ S) : B b z = B y z := by
    unfold b
    rw [B_add,B_add,B_smul,B_smul,(hp z hz).2.1,(hp z hz).2.2,mul_zero,mul_zero,add_zero,zero_add]
  exact (move_direct hx hb hc fun z hz => (hp z hz).1.trans (he z hz).symm).trans
    (move_direct hb hy hd he)

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
