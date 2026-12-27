import EveSpinWeights

/-! Individual blades lift with the specified coefficients and weights.
The lift is constructed before any choice of simple or cascade parameters. -/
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

omit [CharP K 2] in
theorem wedge_smul (x y : Space n alt K) (a b : K) :
    wedge (a • x) (b • y) = (a*b) • wedge x y := by
  apply Matrix.mulVec_injective
  funext v
  have h (c : K) (z : Space n alt K) : B v (c • z) = c * B v z := by
    rw [B_comm,B_smul,B_comm]
  rw [wedge_apply,Matrix.smul_mulVec,wedge_apply,h,h,smul_add,
    smul_smul,smul_smul,smul_smul,smul_smul]
  congr 2 <;> ring

theorem wedge_lie (x y : Space n alt K) : SO.Lie (wedge x y) := by
  rw [SO.lie_test]
  constructor
  · intro i t
    have he := wedge_apply x y (Z K n t)
    rw [B_Z,B_Z,zero_smul,zero_smul,zero_add,Z,Matrix.mulVec_single_one] at he
    exact congrFun he i
  intro v
  change B v ((wedge x y).mulVec v) = 0
  rw [wedge_apply,B_comm,B_add,B_smul,B_smul,B_comm x,B_comm y,mul_comm (B v y),
    CharTwo.add_self_eq_zero]

theorem wedge_sq {x y : Space n alt K} (h : B x y = 0) : wedge x y ^ 2 = 0 := by
  apply Matrix.mulVec_injective
  funext v
  rw [sq,← Matrix.mulVec_mulVec,wedge_apply,wedge_apply,Matrix.zero_mulVec]
  simp only [B_add,B_smul,B_self,h,(B_comm y x).trans h,mul_zero,add_zero,zero_smul]

omit [CharP K 2] in
theorem wedge_ne {x y v : Space n alt K} (h : B v x = 1) (e : B v y = 0) (hy : y ≠ 0) :
    wedge x y ≠ 0 := by
  intro he
  have q := wedge_apply x y v
  rw [he,Matrix.zero_mulVec,h,e,zero_smul,one_smul,zero_add] at q
  exact hy q.symm

theorem scaled_null {x : G.lie} (hx : G.rsq x = 0) (t : K) : G.rsq (t • x) = 0 := by
  apply Subtype.ext
  change (t • x.val) * (t • x.val) = 0
  rw [smul_mul_smul_comm,show x.val*x.val = 0 from congrArg Subtype.val hx,smul_zero]

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem lift_weight (red : G.Reductive) (hp : CentralIsogeny π) (hn : 0 < n)
    (hd : alt = true → 2 ≤ n) {x y : Space n alt K} (h : B x y = 0) (hw : wedge x y ≠ 0)
    {a b : CharTwo.Lattice m}
    (hx : ∀ t, (toMatrix (π.point (T.τ t))).mulVec x = (character a t).val • x)
    (hy : ∀ t, (toMatrix (π.point (T.τ t))).mulVec y = (character b t).val • y) :
    ∃ z : G.lie, z ≠ 0 ∧ T.Weight (a+b) z ∧ project π z = wedge x y := by
  obtain ⟨z,hz,-⟩ := lift_null red hp hn hd (wedge_lie x y) (wedge_sq h)
  refine ⟨z.val,fun e => hw (hz.symm.trans (by rw [e,map_zero])),?_,hz⟩
  intro t
  apply null_ext red hp (by rw [localAd_sq,z.property,map_zero]) (scaled_null z.property _)
  rw [map_smul,hz,project_ad red,hz,wedge_move (spec _ π),hx,hy,wedge_smul,character_add,
    Units.val_mul,mul_assoc,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,mul_one]

variable (red : G.Reductive) (hp : CentralIsogeny π) (hn : 0 < n) (hd : alt = true → 2 ≤ n)
include red hp hn hd

theorem Slots.long (h : Slots π T o u) {i j : Fin n} (hij : i < j) (b : Bool) :
    ∃ z : G.lie, z ≠ 0 ∧ T.Weight (-(u i + pm b (u j))) z ∧
      project π z = wedge (slot K alt i (!o)) (slot K alt j (if b then o else !o)) := by
  rw [show -(u i + pm b (u j)) = -u i + -pm b (u j) by abel]
  apply lift_weight red hp hn hd (B_diff hij.ne _ _)
  · exact wedge_ne (B_same i o) (B_diff hij.ne _ _) (slot_ne K alt j _)
  · intro t
    rw [h]
    cases o <;> rfl
  intro t
  rw [h]
  cases b <;> cases o <;> simp [pm]

theorem Slots.short (h : Slots π T o u) (ha : alt = false) (i : Fin n) :
    ∃ z : G.lie, z ≠ 0 ∧ T.Weight (-(u i)) z ∧
      project π z = wedge (slot K alt i (!o)) (rad K n alt) := by
  have hrad : rad K n alt ≠ 0 := by
    subst alt
    intro he
    simpa [rad,Z] using congrFun he (.inr ⟨0,by decide⟩)
  rw [← add_zero (-u i)]
  apply lift_weight red hp hn hd ((B_comm _ _).trans (B_rad _))
  · exact wedge_ne (B_same i o) ((B_comm _ _).trans (B_rad _)) hrad
  · intro t
    rw [h]
    cases o <;> rfl
  intro t
  rw [fix_rad (spec _ π),character_zero,Units.val_one,one_smul]

theorem Slots.signed {u : Fin n → J.P} (h : Slots π J.T o u) (h₂ : Axes u)
    (d : J.Data) (a : J.P) :
    a ∈ d.signedRoots ↔ Pos alt u a ∨ Pos alt u (-a) := by
  constructor
  · intro ha
    obtain ⟨ha,x,hx,hw⟩ := (d.signed_roots red a).mp ha
    exact h.shape red hp ha hx hw
  have hh (b : J.P) (hb : Pos alt u b) : -b ∈ d.signedRoots := by
    apply (d.signed_roots red _).mpr
    refine ⟨neg_ne_zero.mpr (hb.ne h₂),?_⟩
    rcases hb with ⟨ha,i,rfl⟩|⟨i,j,hij,c,rfl⟩
    · obtain ⟨x,hx,hw,_⟩ := h.short red hp hn hd ha i
      exact ⟨x,hx,hw⟩
    obtain ⟨x,hx,hw,_⟩ := h.long red hp hn hd hij c
    exact ⟨x,hx,hw⟩
  rintro (ha|ha)
  · have q := hh _ ha
    rw [d.mem_signedRoots,neg_neg,or_comm] at q
    exact (d.mem_signedRoots _).mpr q
  simpa only [neg_neg] using hh _ ha

#print axioms wedge_lie
#print axioms wedge_sq
#print axioms lift_weight
#print axioms Slots.long
#print axioms Slots.short
#print axioms Slots.signed
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
