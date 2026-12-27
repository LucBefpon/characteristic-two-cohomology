import CharTwo.SymbolIndexRoots
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-! # Operator strings for the construction of a matched group

Only ordinary endomorphisms are used. The string computation applies
both on word functions and on their endomorphisms by commutators.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open Module.End
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
  {E F H X Y : Module.End L M} {v : M} {m : L}

def br (a : Module.End L M) : Module.End L (Module.End L M) where
  toFun b := a*b-b*a
  map_add' b c := by rw [mul_add,add_mul];abel
  map_smul' c b := by
    rw [mul_smul_comm,smul_mul_assoc,smul_sub];rfl

theorem br_eq (a b : Module.End L M) : br a b = a*b-b*a := rfl

theorem br_apply (a b : Module.End L M) (x : M) : br a b x = a (b x) - b (a x) := rfl

theorem br_skew (a b : Module.End L M) : br a b = -br b a := by rw [br_eq,br_eq,neg_sub]

theorem br_self (a : Module.End L M) : br a a = 0 := sub_self _

theorem br_smul (k : L) (a : Module.End L M) : br (k • a) = k • br a := by
  apply LinearMap.ext
  intro b
  rw [LinearMap.smul_apply,br_eq,br_eq,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem br_br (a b : Module.End L M) : br (br a) (br b) = br (br a b) := by
  apply LinearMap.ext
  intro c
  rw [br_apply,br_eq,br_eq,br_eq,br_eq,br_eq,br_eq]
  noncomm_ring

theorem commute_step (h : br E F = H) (x : M) : E (F x) = H x + F (E x) :=
  sub_eq_iff_eq_add.mp (LinearMap.congr_fun h x)

theorem string_weight (hf : br H F = (-2 : L) • F) (hv : H v = m • v) (n : ℕ) :
    H ((F^n) v) = (m - 2 * n) • (F^n) v := by
  induction n with
  | zero => simp only [pow_zero,one_apply_eq_self,Nat.cast_zero,mul_zero,sub_zero,hv]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,commute_step hf,ih,map_smul,LinearMap.smul_apply,
      Nat.cast_succ,← add_smul]
    congr 1
    ring

theorem string_raise (he : br E F = H) (hf : br H F = (-2 : L) • F)
    (hv : H v = m • v) (hz : E v = 0) (n : ℕ) :
    E ((F^(n+1)) v) = (((n : L)+1)*(m-n)) • (F^n) v := by
  induction n with
  | zero => simp only [pow_one,pow_zero,one_apply_eq_self,commute_step he,hv,hz,
      map_zero,add_zero,Nat.cast_zero,zero_add,sub_zero,one_mul]
  | succ n ih =>
    rw [pow_succ' F (n+1),mul_apply_eq_comp,commute_step he,ih,map_smul,string_weight hf hv,
      pow_succ' F n,mul_apply_eq_comp,Nat.cast_succ,← add_smul]
    congr 1
    ring

theorem string_end (he : br E F = H) (hf : br H F = (-2 : L) • F)
    {p : ℕ} (hv : H v = (p : L) • v) (hz : E v = 0) :
    E ((F^(p+1)) v) = 0 := by rw [string_raise he hf hv hz,sub_self,mul_zero,zero_smul]

def Killed (f : Module.End L M) (x : M) : Prop := ∃ n : ℕ, (f^n) x = 0

theorem killed_zero (f : Module.End L M) : Killed f 0 := ⟨0,map_zero _⟩

theorem Killed.add {x y : M} (hx : Killed F x) (hy : Killed F y) : Killed F (x+y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m+n,?_⟩
  rw [map_add,show (F^(m+n)) y = 0 by rw [pow_add,mul_apply_eq_comp,hn,map_zero],
    add_zero,add_comm m n,pow_add,mul_apply_eq_comp,hm,map_zero]

theorem Killed.smul {x : M} (hx : Killed F x) (c : L) : Killed F (c • x) := by
  obtain ⟨n,hn⟩ := hx
  exact ⟨n,by rw [map_smul,hn,smul_zero]⟩

theorem killed_apply (h : Killed (br F) X) (hv : Killed F v) : Killed F (X v) := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing X v with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hn
    rw [hn,LinearMap.zero_apply]
    exact killed_zero F
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hn
    obtain ⟨p,hp⟩ := hv
    induction p generalizing v with
    | zero =>
      rw [pow_zero,one_apply_eq_self] at hp
      rw [hp,map_zero]
      exact killed_zero F
    | succ p ip =>
      have hy := ih (v := v) (X := br F X) ⟨p+1,hp⟩ hn
      rw [pow_succ,mul_apply_eq_comp] at hp
      obtain ⟨k,hk⟩ := hy.add (ip hp)
      rw [br_apply,sub_add_cancel] at hk
      exact ⟨k+1,by rw [pow_succ,mul_apply_eq_comp,hk]⟩

#print axioms string_raise
#print axioms killed_apply
end PhaseTwo.Manuscript.Forms.Construction
