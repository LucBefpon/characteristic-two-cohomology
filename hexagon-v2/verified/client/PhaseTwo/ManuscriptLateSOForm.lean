import PhaseTwo.ManuscriptLateSOOperator

/-! # Corollary 12.4, the quadratic forms and their polar forms -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
abbrev Vec (n : ℕ) (R : Type) := Letter n → R
abbrev Space (n : ℕ) (alt : Bool) (R : Type) := Index n alt → R

def quad (x : Vec n R) := ∑ i, x (e i) * x (f i)
def polar (x y : Vec n R) := x ⬝ᵥ (sympJ R n).mulVec y

def form (x : Space n alt R) :=
  quad (x ∘ Sum.inl) + ∑ t : Tail alt, x (.inr t) ^ 2

theorem polar_eq (x y : Vec n R) :
    polar x y = ∑ i, (x (e i)*y (f i) + x (f i)*y (e i)) := by
  rw [polar,dotProduct,Minors.sum_pair]
  exact sum_congr rfl fun i _ => by
    simp [Matrix.mulVec,dotProduct,Pf.e_entry,Pf.f_entry,ite_mul]

theorem polar_symm (x y : Vec n R) : polar x y = polar y x := by
  rw [polar_eq,polar_eq]
  exact sum_congr rfl fun i _ => by ring

theorem polar_add (x y z : Vec n R) : polar (x+y) z = polar x z + polar y z :=
  add_dotProduct _ _ _

theorem polar_smul (c : R) (x y : Vec n R) : polar (c • x) y = c * polar x y :=
  smul_dotProduct _ _ _

theorem quad_add (x y : Vec n R) : quad (x+y) = quad x + quad y + polar x y := by
  rw [quad,quad,quad,polar_eq,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem quad_smul (c : R) (x : Vec n R) : quad (c • x) = c^2 * quad x := by
  rw [quad,quad,mul_sum]
  exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring

theorem quad_zero (n : ℕ) (R : Type) [CommRing R] : quad (0 : Vec n R) = 0 := by
  simp [quad]

theorem quad_map (x : Vec n R) (φ : R →+* S) :
    φ (quad x) = quad (fun i => φ (x i)) := by simp [quad]

theorem form_add [CharP R 2] (x y : Space n alt R) :
    form (x+y) = form x + form y + polar (x ∘ Sum.inl) (y ∘ Sum.inl) := by
  have h : (x+y) ∘ (Sum.inl : Letter n → Index n alt) = (x ∘ Sum.inl) + (y ∘ Sum.inl) := rfl
  simp only [form,h,quad_add,Pi.add_apply,CharTwo.add_sq,sum_add_distrib]
  ring

theorem form_smul (c : R) (x : Space n alt R) : form (c • x) = c^2 * form x := by
  have h : (c • x) ∘ (Sum.inl : Letter n → Index n alt) = c • (x ∘ Sum.inl) := rfl
  simp only [form,h,quad_smul,Pi.smul_apply,smul_eq_mul,mul_pow,mul_add,mul_sum]

theorem form_map (x : Space n alt R) (φ : R →+* S) :
    φ (form x) = form (fun i => φ (x i)) := by
  simp [form,quad]

theorem varied [CharP R 2] (x y : Space n alt R) (c : R) :
    form (x+c • y) = form x + c^2 * form y + c * polar (x ∘ Sum.inl) (y ∘ Sum.inl) := by
  rw [form_add,form_smul,polar_symm]
  have h : (c • y) ∘ (Sum.inl : Letter n → Index n alt) = c • (y ∘ Sum.inl) := rfl
  rw [h,polar_smul,polar_symm]

end
end PhaseTwo.ManuscriptLate.SO
