import SpinCliffordVectors

/-!
# The extension to arbitrary quadratic representations in either parity
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} {alt : Bool} {R S : Type} [CommRing R] [CommRing S]

def slot (R : Type) [CommRing R] (alt : Bool) (i : Fin n) (b : Bool) : Space n alt R :=
  if b then F R alt i else E R alt i

theorem phi_slot (i : Fin n) (b : Bool) : phi (slot R alt i b) = gamma R i b := by
  cases b
  · exact phi_E _
  exact phi_F _

theorem q_slot (i : Fin n) (b : Bool) : form (slot R alt i b) = 0 := by
  cases b
  · exact q_E _
  exact q_F _

theorem B_same (i : Fin n) (b : Bool) : B (slot R alt i b) (slot R alt i (!b)) = 1 := by
  cases b
  · rw [show slot R alt i false = E R alt i from rfl,B_E]
    exact Pi.single_eq_same _ _
  rw [show slot R alt i true = F R alt i from rfl,B_F]
  exact Pi.single_eq_same _ _

theorem B_diff {i j : Fin n} (h : i ≠ j) (b c : Bool) :
    B (slot R alt i b) (slot R alt j c) = 0 := by
  cases b <;> cases c <;> simp only [slot,ite_true,Bool.false_eq_true,ite_false,B_E,B_F] <;>
    simp [E,F,ee,ff,h,fe,Minors.e_ne_f]

theorem linear_ext {A : Type} [AddCommGroup A] [Module R A] {u v : Space n alt R →ₗ[R] A}
    (h : ∀ i b, u (slot R alt i b) = v (slot R alt i b))
    (hz : ∀ t : Tail alt, u (Z R n t) = v (Z R n t)) : u = v := by
  apply (Pi.basisFun R (Index n alt)).ext
  rintro (i|t)
  · rw [Pi.basisFun_apply]
    rcases Minors.letter i with hi|hi
    · rw [hi]
      exact h _ false
    rw [hi]
    exact h _ true
  rw [Pi.basisFun_apply]
  exact hz t

variable {A : Type} [Ring A] [Algebra R A]

def Law (v : Space n alt R →ₗ[R] A) : Prop := ∀ x, v x * v x = form x • (1:A)

def radical : {b : Bool} → (Space n b R →ₗ[R] A) → A
  | true,_ => 1
  | false,v => v (Z R n ⟨0,by decide⟩)

variable [CharP R 2] {v : Space n alt R →ₗ[R] A} (h : Law v)
include h

omit [CharP R 2] in
theorem Law.radical_sq : radical v * radical v = 1 := by
  cases alt
  · rw [radical,h _,q_Z,one_smul]
  rw [radical,one_mul]

theorem Law.radical_comm (x : Space n alt R) : Commute (radical v) (v x) := by
  cases alt
  · rw [radical]
    have he := polar_relation v h (Z R n ⟨0,by decide⟩) x
    rw [B_Z,zero_smul] at he
    exact add_right_cancel (he.trans (twice R _).symm)
  exact Commute.one_left _

omit h in
def twist (v : Space n alt R →ₗ[R] A) : Space n alt R →ₗ[R] A where
  toFun x := v x * radical v
  map_add' x y := by rw [map_add,add_mul]
  map_smul' r x := by rw [map_smul,smul_mul_assoc,RingHom.id_apply]

theorem Law.twisted : Law (twist v) := by
  intro x
  change v x * radical v * (v x * radical v) = _
  rw [mul_assoc,← mul_assoc (radical v),(h.radical_comm x).eq,mul_assoc (v x),h.radical_sq,
    mul_one,h x]

omit [CharP R 2] in
theorem Law.twisted_Z (t : Tail alt) : twist v (Z R n t) = 1 := by
  cases alt
  · rw [show t = ⟨0,by decide⟩ from Subsingleton.elim (α := Fin 1) _ _]
    exact h.radical_sq
  exact Fin.elim0 t

def Law.pairs (h : Law v) : Pairs n A where
  op i b := v (slot R alt i b)
  nil i b := by rw [h _,q_slot,zero_smul]
  cross i b := by rw [polar_relation v h,B_same,one_smul]
  distant i j e b c := by
    have he := polar_relation v h (slot R alt i b) (slot R alt j c)
    rw [B_diff e,zero_smul] at he
    exact add_right_cancel (he.trans (twice R _).symm)

def Law.fromMatrix (h : Law v) : Mat n R →ₐ[R] A := h.twisted.pairs.lift R

theorem Law.fromMatrix_phi (x : Space n alt R) : h.fromMatrix (phi x) = v x * radical v := by
  have he : h.fromMatrix.toLinearMap.comp phi = twist v := by
    apply linear_ext
    · intro i b
      rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,phi_slot,Law.fromMatrix,Pairs.lift_gamma]
      rfl
    intro t
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,phi_Z,map_one,h.twisted_Z]
  exact LinearMap.congr_fun he x

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
