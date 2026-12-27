import SpinRootExchange
import SpinSymplecticCentral

/-!
# The n independent parameters of the diagonal Clifford torus
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford
variable {i j : Fin n} {b c : Bool}

open PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (tuple choose_scale)
variable {k : Fin n}

/-- On the half of the basis with bit k set, the entry at all ones is t k.
Removing any other bit i multiplies the entry by t i. Reversion forces the
other half of the entries. -/
def weight (k : Fin n) (t : Fin n → Rˣ) (x : Bits n) : Rˣ :=
  if x k then t k * ∏ i, if x i then 1 else t i
  else (t k * ∏ i, if x i then t i else 1)⁻¹

theorem weight_mul (k : Fin n) (t v : Fin n → Rˣ) (x : Bits n) :
    weight k (t*v) x = weight k t x * weight k v x := by
  have a (i : Fin n) : (if x i then (1 : Rˣ) else t i * v i) =
      (if x i then 1 else t i) * (if x i then 1 else v i) := by split <;> simp
  have d (i : Fin n) : (if x i then t i * v i else 1) =
      (if x i then t i else 1) * (if x i then v i else 1) := by split <;> simp
  simp only [weight,Pi.mul_apply,a,d,Finset.prod_mul_distrib]
  split
  · ac_rfl
  simp only [mul_inv_rev]
  ac_rfl

theorem weight_map (k : Fin n) (t : Fin n → Rˣ) (x : Bits n) (u : R →+* S) :
    u (weight k t x).val = (weight k (fun i => Units.map u.toMonoidHom (t i)) x).val := by
  change (Units.map u.toMonoidHom (weight k t x)).val = _
  apply congrArg Units.val
  simp only [weight,apply_ite (Units.map u.toMonoidHom),map_one,map_mul,map_prod,map_inv]

theorem unit_weight (k i : Fin n) (r : Rˣ) (x : Bits n) :
    weight k (tuple i r) x =
      if i = k then (if x k then r else r⁻¹) else factor i k false true r x := by
  have a : (∏ l, if x l then 1 else tuple i r l) = if x i then 1 else r := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [tuple]
    intro l _ h
    simp [tuple,h]
  have d : (∏ l, if x l then tuple i r l else 1) = if x i then r else 1 := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [tuple]
    intro l _ h
    simp [tuple,h]
  rw [weight,a,d]
  by_cases e : i = k
  · subst i
    cases hk : x k <;> simp [tuple]
  cases hi : x i <;> cases hk : x k <;> simp [hi,hk,tuple,e,Ne.symm e,factor]

def allOnes (n : ℕ) : Bits n := fun _ => true

theorem weight_top (k : Fin n) (t : Fin n → Rˣ) : weight k t (allOnes n) = t k := by
  simp [weight,allOnes]

theorem weight_bottom (k : Fin n) (t : Fin n → Rˣ) :
    weight k t (complement n (allOnes n)) = (t k)⁻¹ := by
  simp [weight,allOnes,complement]

theorem weight_one_bit (h : i ≠ k) (t : Fin n → Rˣ) :
    weight k t (flip i (allOnes n)) = t k * t i := by
  rw [weight,flip_away h.symm,ite_eq_left (show allOnes n k = true from rfl),
    Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [allOnes]
  intro j _ hj
  simp [flip_away hj,allOnes]

theorem distinct_weights [CharP K 2] [Infinite K] (k : Fin n) {x y : Bits n} (h : x ≠ y) :
    ∃ t : Fin n → Kˣ, (weight k t x).val ≠ (weight k t y).val := by
  obtain ⟨r,hr,_,hr'⟩ := choose_scale K
  by_cases e : x k = y k
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hne : i ≠ k := by rintro rfl; contradiction
    refine ⟨tuple i r,fun he => ?_⟩
    have hu := Units.ext he
    rw [unit_weight,unit_weight,ite_eq_right hne,ite_eq_right hne] at hu
    unfold factor at hu
    rw [e] at hu
    cases hx : x i <;> cases hy : y i <;> cases hk : y k <;>
      simp [hx,hy,hk,hr,Ne.symm hr] at hi hu
  refine ⟨tuple k r,fun he => ?_⟩
  have hu := Units.ext he
  rw [unit_weight,unit_weight,ite_eq_left rfl,ite_eq_left rfl] at hu
  cases hx : x k <;> cases hy : y k <;> simp [hx,hy,hr',Ne.symm hr'] at e hu

#print axioms distinct_weights

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
