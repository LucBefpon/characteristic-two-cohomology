import SpinDirectSource

/-!
# The torus map in the hyperbolic coordinates of Corollary 12.4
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

open PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (tuple)
variable {k l : Fin n}

/-- The multiplier on eᵢ. The distinguished coordinate has the negative
of twice its own exponent and of each other exponent. -/
def multiplier (k : Fin n) (t : Fin n → Rˣ) (i : Fin n) : Rˣ :=
  if i = k then (t k * ∏ j, t j)⁻¹ else t i

theorem weight_edge (k i : Fin n) (t : Fin n → Rˣ) :
    weight k t (flip i (allOnes n)) = multiplier k t i * t k := by
  by_cases h : i = k
  · subst i
    let v (j : Fin n) := if flip k (allOnes n) j then t j else 1
    have he : t k * ∏ j, v j = ∏ j, t j := by
      rw [← Finset.mul_prod_erase _ v (Finset.mem_univ k),
        show v k = 1 by simp [v,allOnes],one_mul,
        ← Finset.mul_prod_erase _ t (Finset.mem_univ k)]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        simp [v,flip_away (Finset.mem_erase.mp hj).1,allOnes]
    rw [weight,ite_eq_right (by simp [allOnes]),he,multiplier,ite_eq_left rfl,
      mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  rw [weight_one_bit h,multiplier,ite_eq_right h,mul_comm]

theorem scaled_slot [CharP R 2] {g : End n alt R} {t : Fin n → Rˣ}
    (a : Realizes (Matrix.diagonal fun x => (weight k t x).val) g) (i : Fin n) (b : Bool) :
    g.mulVec (slot R alt i b) =
      (if b then (multiplier k t i)⁻¹ else multiplier k t i).val • slot R alt i b := by
  have h := diag_ratio a (flip i (allOnes n)) (i := i) (by simp [allOnes])
  rw [weight_edge,Units.val_mul,Clifford.flip_flip,weight_top] at h
  have he := (t k).isUnit.mul_right_cancel h
  have hr (x : Bits n) (hx : x i = b) : (weight k t x).val =
      (if b then (multiplier k t i)⁻¹ else multiplier k t i).val * (weight k t (flip i x)).val := by
    cases b
    · rw [diag_ratio a x hx,← he]; rfl
    rw [diag_ratio a (flip i x) (i := i) (by rw [flip_here,hx];rfl),Clifford.flip_flip,← he,
      ← mul_assoc,ite_eq_left rfl,Units.inv_mul,one_mul]
  have hm : Matrix.diagonal (fun x => (weight k t x).val) * gamma R i b =
      ((if b then (multiplier k t i)⁻¹ else multiplier k t i).val • gamma R i b) *
        Matrix.diagonal (fun x => (weight k t x).val) := by
    ext x y
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
    by_cases hx : x i = b
    · by_cases hy : flip i x = y
      · subst y; simp [gamma,hx,hr x hx]
      simp [gamma,hx,hy]
    simp [gamma,hx]
  apply phi_injective
  rw [← a.conjugate,map_smul,phi_slot,hm,mul_assoc,a.right,mul_one]

variable [CharP K 2] [IsAlgClosed K] (alt K) (h : k ≠ l)

theorem torus_action (t : Fin n → Rˣ) (i : Fin n) (b : Bool) :
    (toMatrix ((π K n alt).point ((torus alt K h).hom R t))).mulVec (slot R alt i b) =
      (if b then (multiplier k t i)⁻¹ else multiplier k t i).val • slot R alt i b := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  have a := (linear K n alt).realizes ((torus alt K h).hom R t)
  rw [torus_diag] at a
  exact scaled_slot a i b

theorem torus_axis (hn : 0 < n) (he : alt = true → 2 ≤ n) (u : Rˣ) (hu : u.val^2 = 1) :
    (torus alt K h).hom R (tuple k u) = (axis K hn he).point u.val hu := by
  have hi : u⁻¹ = u := inv_eq_of_mul_eq_one_right (Units.ext (show u.val * u.val = 1 by rwa [← sq]))
  apply faithful
  rw [torus_diag,show (linear K n alt).rep R ((axis K hn he).point u.val hu) = u.val • 1 from
    (scalar_lift K hn he hu).choose_spec.2]
  ext x y
  simp [Matrix.diagonal_apply,Matrix.one_apply,unit_weight,hi,mul_ite]

def exponents (k : Fin n) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
  if i = k then -(v k + ∑ j, v j) else v i

theorem cocharacter_map (k i : Fin n) (v : Fin n → ℤ) (z : Rˣ) :
    multiplier k (fun j => z ^ v j) i = z ^ exponents k v i := by
  have H : z ^ (∑ j, v j) = ∏ j, z ^ v j := by
    generalize (Finset.univ : Finset (Fin n)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s h ih => rw [Finset.prod_insert h,Finset.sum_insert h,zpow_add,ih]
  unfold multiplier exponents
  split
  · rw [zpow_neg,zpow_add,H]
  rfl

theorem sum_replace (k : Fin n) (v : Fin n → ℤ) (x : ℤ) :
    (∑ i, if i = k then x else v i) = x + (∑ j, v j) - v k := by
  have e := Finset.add_sum_erase Finset.univ v (Finset.mem_univ k)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),ite_eq_left rfl]
  have h : (∑ i ∈ Finset.univ.erase k, if i = k then x else v i) =
      ∑ i ∈ Finset.univ.erase k, v i :=
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
  rw [h]; omega

theorem even_sum_iff (k : Fin n) (w : Fin n → ℤ) :
    (∃ v, exponents k v = w) ↔ Even (∑ i, w i) := by
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨-v k,?_⟩
    unfold exponents
    rw [sum_replace]; omega
  rintro ⟨s,hs⟩
  refine ⟨fun i => if i = k then -s else w i,?_⟩
  funext i
  unfold exponents
  rw [sum_replace]
  by_cases e : i = k
  · subst i; simp only [ite_true]; omega
  simp [e]


#print axioms torus_action
#print axioms torus_axis
#print axioms cocharacter_map
#print axioms even_sum_iff

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
