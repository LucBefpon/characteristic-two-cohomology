import PhaseTwo.ManuscriptLinearFrame

/-! # Section 12, independence of ordered bitableaux on square-zero matrices -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


open MvPolynomial

def level (l : Pairs n) : ℕ :=
  (l.map fun x => tileDegree (pos x) (neg x) + (x.1.card-1)*columnDegree (topCol n)).sum

variable (K) [CharP K 2]

theorem init_word (l : Pairs n) (h : Ordered l) :
    Initial (product (test K n) l) (level l) (monomial (code l) 1) := by
  induction l with
  | nil =>
    rw [code_nil]
    simpa only [product,level,List.map_nil,List.prod_nil,List.sum_nil,monomial_zero',map_one]
      using (Initial.one (R := Coordinates n K))
  | cons x l ih =>
    obtain ⟨hi,he,hb⟩ := h.bounds (x := x) List.mem_cons_self
    have hl : Ordered l :=
      ⟨fun y hy => h.sizes _ (List.mem_cons_of_mem x hy),
        fun y hy => h.mixed _ (List.mem_cons_of_mem x hy),
        (List.pairwise_cons.mp h.left).2,(List.pairwise_cons.mp h.right).2⟩
    have hv := ((lead K x.1 x.2 he hb).mul
      (initial_power K (initial_det K n) (x.1.card-1))).mul (ih hl)
    rw [monomial_mul_monomial,one_mul,monomial_mul_monomial,one_mul] at hv
    change Initial (minor (family (basisMatrix K n) (scale K n)) x.1 x.2 *
      product (test K n) l) _ _
    rw [family_minor _ _ (basis_det K n) _ _ hi,code_cons,
      add_right_comm (mark (pos x)) ((x.1.card-1) • mark (topCol n))]
    exact hv

theorem init_table (x : Standard n) :
    Initial (atTable (test K n) x) (level x.val) (monomial (code x.val) 1) :=
  init_word K x.val x.property

theorem independent (n : ℕ) :
    LinearIndependent K (atTable (test K n)) := by
  classical
  rw [linearIndependent_iff]
  intro g hg
  by_contra hn
  obtain ⟨x,hx,hmin⟩ := exists_min_image g.support (fun t => level t.val)
    (Finsupp.support_nonempty_iff.mpr hn)
  let u : Standard n → Coordinates n K := fun y =>
    if level y.val = level x.val then g y • monomial (code y.val) 1 else 0
  have hh (y) (hy : y ∈ g.support) :
      Initial (g y • atTable (test K n) y) (level x.val) (u y) := by
    have ht := (init_table K y).smul (g y)
    by_cases he : level y.val = level x.val
    · rw [show u y = _ from ite_eq_left he,← he]
      exact ht
    rw [show u y = 0 from ite_eq_right he]
    exact ht.lower (lt_of_le_of_ne (hmin y hy) (Ne.symm he))
  have hs := Initial.sum hh
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at hg
  rw [hg] at hs
  have he := congrArg (fun p : Coordinates n K => p.coeff (code x.val)) hs.of_zero
  rw [coeff_sum,sum_eq_single_of_mem x hx] at he
  · have hu : u x = g x • monomial (code x.val) 1 := ite_eq_left rfl
    rw [hu,coeff_smul,coeff_monomial,ite_eq_left rfl,smul_eq_mul,mul_one] at he
    exact (Finsupp.mem_support_iff.mp hx) (by simpa using he)
  intro y _ hy
  have hne : code y.val ≠ code x.val := fun h => hy (code_inj h)
  unfold u
  split
  · simp [coeff_monomial,hne]
  simp

end
end PhaseTwo.ManuscriptLate.LinearCone
