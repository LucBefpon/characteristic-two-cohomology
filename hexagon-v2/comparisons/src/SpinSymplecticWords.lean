import SpinSymplecticCentral
import SpinCliffordVectors

/-!
# Writing diagonal elements as products of commutators over the Laurent algebra
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Symplectic
noncomputable section
open CharTwo CharTwo.AffineGroup
open Orthogonal (Slot Space vec polar mate e f polar_smul polar_vec polar_symm mate_mate)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {n : ℕ}

open scoped commutatorElement

variable [CharP R 2]

def shear (a : Slot n) (s : R) := Sp.shift (vec R a) s

theorem apply_shear (a : Slot n) (s : R) (x : Space n R) :
    Sp.act (shear a s) x = x + (x (mate a) * s) • vec R a := by
  rw [shear,Sp.act_shift,polar_vec]

theorem shear_add (a : Slot n) (s t : R) :
    shear a (s+t) = shear a s * shear a t := by
  apply Sp.act_ext
  intro b
  rw [Sp.act_mul,apply_shear,apply_shear,apply_shear,Pi.add_apply,Pi.smul_apply,
    show vec R a (mate a) = 0 from Pi.single_eq_of_ne (Orthogonal.mate_ne a) 1,smul_zero,
    add_zero,add_assoc,mul_add,add_smul,add_comm (_ • vec R a)]

theorem shear_scale (a : Slot n) (s : R) (t : Fin n → Rˣ) :
    diagonal t * shear a s = shear a ((weight t a : R)^2 * s) * diagonal t := by
  apply Sp.act_ext
  intro b
  rw [Sp.act_mul,Sp.act_mul,apply_shear,apply_shear,map_add,map_smul,diagonal_act t a,
    smul_smul,diagonal_apply,wt_mate]
  congr 2
  let u := weight t a
  change _ = (↑(u⁻¹) * _ * (u.val^2*s))
  rw [sq u.val,← mul_assoc,← mul_assoc,mul_right_comm (↑(u⁻¹) : R) _ u.val,
    Units.inv_mul,one_mul]
  ring

variable (K) [Infinite K] [CharP K 2]

include K in
theorem shear_word (a : Slot n) (s : R) :
    shear a s ∈ _root_.commutator (Sp.Mat n R) := by
  obtain ⟨r,_,hr,_⟩ := choose_scale K
  let u := Units.map (algebraMap K R).toMonoidHom r
  let t : Fin n → Rˣ := fun _ => if a.2 then u⁻¹ else u
  have hw : weight t a = u := by unfold weight t; split <;> simp_all only [inv_inv]
  let c := r.val^2-1
  have hc : c ≠ 0 := sub_ne_zero.mpr hr
  let x := algebraMap K R c⁻¹ * s
  have hx : (weight t a : R)^2 * x = s + x := by
    rw [hw,← sub_eq_iff_eq_add,← sub_one_mul]
    have he : u.val^2 - 1 = algebraMap K R c := by
      rw [show c = _ - _ from rfl,map_sub,map_pow,map_one]
      rfl
    rw [he,show x = _ * _ from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have e : ⁅diagonal t,shear a x⁆ = shear a s := by
    rw [commutatorElement_def,shear_scale,hx,mul_inv_cancel_right,shear_add,mul_inv_cancel_right]
  rw [← e]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

omit [Infinite K] [CharP K 2] in
theorem shear_fixed (a b : Slot n) (s : R) (h : mate a ≠ b) :
    Sp.act (shear a s) (vec R b) = vec R b := by
  rw [apply_shear,show vec R b (mate a) = 0 from Pi.single_eq_of_ne h 1,zero_mul,
    zero_smul,add_zero]

omit [Infinite K] [CharP K 2] in
theorem shear_opposite (a : Slot n) (s : R) :
    Sp.act (shear a s) (vec R (mate a)) = vec R (mate a) + s • vec R a := by
  rw [apply_shear,show vec R (mate a) (mate a) = 1 from Pi.single_eq_same _ _,one_mul]

def exchange (a : Slot n) (r : Rˣ) : Sp.Mat n R :=
  shear a r.val * (shear (mate a) (↑(r⁻¹) : R) * shear a r.val)

omit [Infinite K] [CharP K 2] in
theorem exchange_first (a : Slot n) (r : Rˣ) :
    Sp.act (exchange a r) (vec R a) = (↑(r⁻¹) : R) • vec R (mate a) := by
  have ho : Sp.act (shear (mate a) (↑(r⁻¹) : R)) (vec R a) =
      vec R a + (↑(r⁻¹) : R) • vec R (mate a) := by
    simpa only [mate_mate] using shear_opposite (mate a) (↑(r⁻¹) : R)
  rw [exchange,Sp.act_mul,Sp.act_mul,shear_fixed _ _ _ (Orthogonal.mate_ne _),ho,
    map_add,map_smul,shear_fixed _ _ _ (Orthogonal.mate_ne _),shear_opposite,smul_add,
    smul_smul,Units.inv_mul,one_smul,add_comm (_ • _),← add_assoc,Clifford.twice R,zero_add]

omit [Infinite K] [CharP K 2] in
theorem exchange_second (a : Slot n) (r : Rˣ) :
    Sp.act (exchange a r) (vec R (mate a)) = r.val • vec R a := by
  have ho : Sp.act (shear (mate a) (↑(r⁻¹) : R)) (vec R a) =
      vec R a + (↑(r⁻¹) : R) • vec R (mate a) := by
    simpa only [mate_mate] using shear_opposite (mate a) (↑(r⁻¹) : R)
  rw [exchange,Sp.act_mul,Sp.act_mul,shear_opposite,map_add,map_smul,ho,
    shear_fixed _ _ _ (Orthogonal.mate_ne _),smul_add,smul_smul,Units.mul_inv,one_smul,
    add_comm (_ • _),← add_assoc,Clifford.twice R,zero_add,map_smul,
    shear_fixed _ _ _ (Orthogonal.mate_ne _)]

omit [Infinite K] [CharP K 2] in
theorem exchange_away {a b : Slot n} (h : a.1 ≠ b.1) (r : Rˣ) :
    Sp.act (exchange a r) (vec R b) = vec R b := by
  have h₁ : mate a ≠ b := fun e => h (show (mate a).1 = b.1 from congrArg Prod.fst e)
  have h₂ : mate (mate a) ≠ b := fun e => h (show (mate (mate a)).1 = b.1 from congrArg Prod.fst e)
  rw [exchange,Sp.act_mul,Sp.act_mul,shear_fixed _ _ _ h₁,shear_fixed _ _ _ h₂,
    shear_fixed _ _ _ h₁]

omit [Infinite K] [CharP K 2] in
theorem torus_word (i : Fin n) (r : Rˣ) :
    diagonal (tuple i r) = exchange (e i) r * exchange (e i) (1 : Rˣ) := by
  apply Sp.act_ext
  intro b
  rw [Sp.act_mul,diagonal_act]
  by_cases hi : i = b.1
  · rcases b with ⟨j,_|_⟩ <;> change i = j at hi <;> subst j
    · rw [exchange_first,inv_one,Units.val_one,one_smul,exchange_second]
      simp [weight,tuple,e]
    change _ = Sp.act _ (Sp.act _ (vec R (mate (e i))))
    rw [exchange_second,Units.val_one,one_smul,exchange_first]
    simp [weight,tuple,mate]
  rw [exchange_away (a := e i) hi,exchange_away (a := e i) hi]
  simp [weight,tuple,Ne.symm hi]

include K
theorem exchange_word (a : Slot n) (r : Rˣ) :
    exchange a r ∈ _root_.commutator (Sp.Mat n R) :=
  Subgroup.mul_mem _ (shear_word K _ _) (Subgroup.mul_mem _ (shear_word K _ _) (shear_word K _ _))

theorem diagonal_word (t : Fin n → Rˣ) :
    diagonal t ∈ _root_.commutator (Sp.Mat n R) := by
  have he : ∏ i, tuple i (t i) = t := by
    funext i
    simp [Finset.prod_apply,tuple]
  change t ∈ (_root_.commutator (Sp.Mat n R)).comap (diagHom n R)
  rw [← he]
  apply Subgroup.prod_mem
  intro i _
  change diagonal (tuple i (t i)) ∈ _root_.commutator (Sp.Mat n R)
  rw [torus_word]
  exact Subgroup.mul_mem _ (exchange_word K _ _) (exchange_word K _ _)

end
end PhaseTwo.ManuscriptLate.SpinComparison.Symplectic
