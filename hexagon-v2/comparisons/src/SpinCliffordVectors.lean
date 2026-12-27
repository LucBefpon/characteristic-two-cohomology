import SpinCliffordLift

/-!
# Splitting the printed quadratic form in the matrix algebra
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} {alt : Bool} {R S : Type} [CommRing R] [CommRing S]

def E (R : Type) [CommRing R] (alt : Bool) (i : Fin n) : Space n alt R :=
  Pi.single (.inl (e i)) 1

def F (R : Type) [CommRing R] (alt : Bool) (i : Fin n) : Space n alt R :=
  Pi.single (.inl (f i)) 1

def Z (R : Type) [CommRing R] (n : ℕ) (t : Tail alt) : Space n alt R :=
  Pi.single (.inr t) 1

theorem ee {i j : Fin n} : e i = e j ↔ i = j :=
  ⟨fun h => by simpa only [Minors.idx_e] using congrArg Minors.idx h,congrArg e⟩

theorem ff {i j : Fin n} : f i = f j ↔ i = j :=
  ⟨fun h => by simpa only [Minors.idx_f] using congrArg Minors.idx h,congrArg f⟩

theorem fe (i j : Fin n) : f i ≠ e j := Ne.symm (Minors.e_ne_f j i)

def B (x y : Space n alt R) := SO.polar (x ∘ Sum.inl) (y ∘ Sum.inl)

theorem B_E (x : Space n alt R) (i : Fin n) : B (E R alt i) x = x (.inl (f i)) := by
  simp [B,SO.polar_eq,E,Pi.single_apply,ee,fe,ite_mul]

theorem B_F (x : Space n alt R) (i : Fin n) : B (F R alt i) x = x (.inl (e i)) := by
  simp [B,SO.polar_eq,F,Pi.single_apply,ff,Minors.e_ne_f,ite_mul]

theorem B_Z (x : Space n alt R) (t : Tail alt) : B (Z R n t) x = 0 := by
  simp [B,SO.polar_eq,Z]

theorem q_E (i : Fin n) : form (E R alt i) = 0 := by
  simp [form,SO.quad,E,Pi.single_apply,fe]

theorem q_F (i : Fin n) : form (F R alt i) = 0 := by
  simp [form,SO.quad,F,Pi.single_apply,Minors.e_ne_f]

theorem q_Z (t : Tail alt) : form (Z R n t) = 1 := by
  simp [form,SO.quad,Z,Pi.single_apply,ite_pow]

def term (x : Space n alt R) (i : Fin n) :=
  x (.inl (e i)) • gamma R i false + x (.inl (f i)) • gamma R i true

def phi : Space n alt R →ₗ[R] Mat n R where
  toFun x := (∑ i, term x i) + (∑ t : Tail alt, x (.inr t)) • 1
  map_add' x y := by
    simp only [term,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    simp only [term,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,smul_add,RingHom.id_apply,
      ← Finset.mul_sum]

theorem phi_E (i : Fin n) : phi (E R alt i) = gamma R i false := by
  simp [phi,term,E,Pi.single_apply,ee,fe,ite_smul]

theorem phi_F (i : Fin n) : phi (F R alt i) = gamma R i true := by
  simp [phi,term,F,Pi.single_apply,ff,Minors.e_ne_f,ite_smul]

theorem phi_Z (t : Tail alt) : phi (Z R n t) = 1 := by
  simp [phi,term,Z,Pi.single_apply]

theorem phi_map (x : Space n alt R) (u : R →+* S) :
    (phi x).map u = phi (u ∘ x) := by
  ext i j
  have h (k : Fin n) (b : Bool) : u (gamma R k b i j) = gamma S k b i j :=
    congrArg (fun m : Mat n S => m i j) (gamma_map u k b)
  simp only [phi,term,LinearMap.coe_mk,AddHom.coe_mk,Matrix.map_apply,Matrix.add_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_sum,map_mul,h,
    Function.comp_apply,Matrix.one_apply]
  split <;> simp

theorem term_square (x : Space n alt R) (i : Fin n) :
    term x i * term x i = (x (.inl (e i)) * x (.inl (f i))) • (1 : Mat n R) := by
  have h₀ : gamma R i false * gamma R i false = 0 := (operators n R).nil _ _
  have h₁ : gamma R i true * gamma R i true = 0 := (operators n R).nil _ _
  have h : gamma R i false * gamma R i true + gamma R i true * gamma R i false = 1 :=
    (operators n R).cross i false
  simp only [term,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h₀,h₁,smul_zero,
    zero_add,add_zero,smul_smul]
  rw [mul_comm (x (.inl (f i))),← smul_add,add_comm,h]

theorem term_comm (x : Space n alt R) {i j : Fin n} (h : i ≠ j) :
    Commute (term x i) (term x j) := by
  unfold term
  apply Commute.add_left <;> apply Commute.smul_left <;>
    apply Commute.add_right <;> apply Commute.smul_right <;>
    exact (operators n R).distant _ _ h _ _

variable [CharP R 2]

theorem twice (R : Type) [CommRing R] [CharP R 2] {A : Type} [AddCommGroup A] [Module R A] (z : A) : z + z = 0 := by
  rw [← two_smul R,CharTwo.two_eq_zero,zero_smul]

theorem square_add (M N : Mat n R) (hm : Commute M N) :
    (M+N)*(M+N) = M*M + N*N := by
  rw [add_mul,mul_add,mul_add,hm.eq,← add_assoc,add_assoc (M*M),twice (R := R),add_zero]

theorem sum_square (x : Space n alt R) (s : Finset (Fin n)) :
    (∑ i ∈ s, term x i) * (∑ i ∈ s, term x i) =
      (∑ i ∈ s, x (.inl (e i)) * x (.inl (f i))) • (1 : Mat n R) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,square_add _ _ (Commute.sum_right _ _ _
      (fun j hj => term_comm x (by rintro rfl; contradiction))),term_square,ih,add_smul]

theorem phi_square (x : Space n alt R) :
    phi x * phi x = form x • (1 : Mat n R) := by
  unfold phi
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [square_add _ _ ((Commute.one_right _).smul_right _),sum_square,smul_mul_assoc,
    mul_smul_comm,one_mul,smul_smul,← sq,CharTwo.sum_sq,← add_smul]
  rfl

theorem polar_relation {A : Type} [Ring A] [Algebra R A] (v : Space n alt R →ₗ[R] A)
    (h : ∀ x, v x * v x = form x • (1:A)) (x y : Space n alt R) :
    v x * v y + v y * v x = B x y • (1:A) := by
  have e := h (x+y)
  rw [map_add,add_mul,mul_add,mul_add,h,h,SO.form_add,add_smul,add_smul] at e
  unfold B
  exact add_left_cancel (a := form x • (1:A) + form y • (1:A))
    (by rw [← e]; abel)

theorem phi_injective : Function.Injective (phi (n := n) (alt := alt) (R := R)) := by
  intro x y h
  have hp (z : Space n alt R) : B z x = B z y := by
    apply scalar_injective n R
    have hz (v : Space n alt R) := polar_relation phi (fun w : Space n alt R => phi_square w) z v
    exact (hz x).symm.trans (by rw [h]; exact hz y)
  have he (i : Fin n) : x (.inl (e i)) = y (.inl (e i)) := by
    simpa only [B_F] using hp (F R alt i)
  have hf (i : Fin n) : x (.inl (f i)) = y (.inl (f i)) := by
    simpa only [B_E] using hp (E R alt i)
  funext a
  rcases a with i | t
  · rcases Minors.letter i with hi|hi
    · rw [hi,he]
    rw [hi,hf]
  cases alt
  · simp only [phi,term,LinearMap.coe_mk,AddHom.coe_mk,he,hf,
      add_right_inj] at h
    rw [show t = ⟨0,by decide⟩ from Subsingleton.elim (α := Fin 1) _ _]
    have heq : (∑ t : Fin 1, x (.inr t)) = ∑ t : Fin 1, y (.inr t) := scalar_injective n R h
    rwa [Fin.sum_univ_one,Fin.sum_univ_one] at heq
  exact Fin.elim0 t

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
