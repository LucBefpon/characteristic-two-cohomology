import CharTwo.LocalPolynomialH
import CharTwo.LocalPolynomialDimension

/-!
# A polynomial coordinate dual to a central toral line

Suppose a differential on B[X] extends that on B and takes X to
X² + q for an arbitrary coefficient q. If the differential of a
polynomial is constant then the polynomial is cohomologous, in the
sense of differing by a boundary, to a constant. The leading odd
coefficient must vanish. Subtracting the boundary of the corresponding
odd power eliminates the leading even coefficient. This works in the
presence of arbitrary zero divisors in B.
-/

namespace CharTwo.Local.ToralVariable
open _root_.Polynomial
noncomputable section
set_option autoImplicit false
variable {K B : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
    {D : Differential K B} {E : Differential K B[X]} {q : B}
    (hc : ∀ b : B, E.d (C b) = C (D.d b)) (hx : E.d X = X^2 + C q)

include hc hx

theorem odd_monomial (n : ℕ) (b : B) :
    E.d (C b * X^(2*n+1)) =
      C b * X^(2*n+2) + C (b*q) * X^(2*n) + C (D.d b) * X^(2*n+1) := by
  have he : E.d (X^(2*n)) = 0 := by
    rw [Nat.mul_comm,pow_mul,pow_two,E.product,twice K]
  rw [E.product,hc,mul_comm (X^_),pow_succ,E.product,he,mul_zero,add_zero,hx,mul_add,
    ← pow_add,mul_add,map_mul,mul_comm (X^_) (C q),← mul_assoc]

theorem high_zero (i n : ℕ) (hi : i+1 < n) (b : B) :
    (E.d (C b * X^i)).coeff n = 0 := by
  rcases Nat.even_or_odd i with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · have he : E.d (X^(m+m)) = 0 := by rw [pow_add,E.product,twice K]
    rw [E.product,he,hc,mul_zero,zero_add,mul_comm,coeff_C_mul_X_pow,ite_eq_right (by omega)]
  · rw [odd_monomial hc hx,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
      coeff_C_mul_X_pow,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      zero_add,zero_add]

theorem odd_coeff (n : ℕ) (b : B) : (E.d (C b * X^(2*n+1))).coeff (2*n+2) = b := by
  rw [odd_monomial hc hx,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    coeff_C_mul_X_pow,ite_eq_left rfl,ite_eq_right (by omega),ite_eq_right (by omega),
    add_zero,add_zero]

theorem even_bound (p : B[X]) (n : ℕ) (hn : p.natDegree ≤ 2*n+1) {c : B}
    (hp : E.d p = C c) : p.natDegree ≤ 2*n := by
  have he := p.as_sum_range_C_mul_X_pow' (show p.natDegree < 2*n+2 by omega)
  have h₁ := congrArg (fun z : B[X] => z.coeff (2*n+2)) hp
  rw [he,map_sum,finsetSum_coeff,Finset.sum_eq_single_of_mem (2*n+1)
      (Finset.mem_range.mpr (by omega)),odd_coeff hc hx,coeff_C_of_ne_zero (by omega)] at h₁
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases h : j = 2*n+1
    · exact h.symm ▸ h₁
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  intro j hj hne
  exact high_zero hc hx _ _ (by have := Finset.mem_range.mp hj;omega) _

theorem reduce (n : ℕ) (p : B[X]) (hn : p.natDegree ≤ 2*n+1) {c : B} (hp : E.d p = C c) :
    ∃ (b : B) (w : B[X]), p = C b + E.d w := by
  induction n generalizing p with
  | zero =>
    have he := even_bound hc hx p _ hn hp
    exact ⟨p.coeff 0,0,by rw [map_zero E.d,add_zero];exact eq_C_of_natDegree_eq_zero (by omega)⟩
  | succ n ih =>
    have he := even_bound hc hx p _ hn hp
    let v := C (p.coeff (2*n+2)) * X^(2*n+1)
    have hl : (p - E.d v).natDegree ≤ 2*n+1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [coeff_sub]
      by_cases h : j = 2*n+2
      · rw [h,odd_coeff hc hx,sub_self]
      rw [high_zero hc hx _ _ (by omega),coeff_eq_zero_of_natDegree_lt (by omega),sub_zero]
    obtain ⟨b,w,hw⟩ := ih _ hl (by rw [map_sub,E.sq,sub_zero,hp])
    exact ⟨b,w+v,by rw [map_add,← add_assoc,← hw,sub_add_cancel]⟩

theorem normal (p : B[X]) {c : B} (hp : E.d p = C c) :
    ∃ (b : B) (w : B[X]), p = C b + E.d w :=
  reduce hc hx p.natDegree _ (by omega) hp

theorem bijective : Function.Bijective (D.map E CAlgHom hc) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx'
    obtain ⟨z,rfl⟩ := D.cls_surjective x
    change E.cls (D.mapCycles E CAlgHom hc z) = 0 at hx'
    rw [E.cls_eq_zero_iff] at hx'
    obtain ⟨p,hp⟩ := hx'
    change E.d p = C z.val at hp
    obtain ⟨b,w,rfl⟩ := normal hc hx p hp
    rw [map_add,hc,E.sq,add_zero] at hp
    exact D.cls_eq_zero_iff.mpr ⟨b,C_injective hp⟩
  · intro x
    obtain ⟨z,rfl⟩ := E.cls_surjective x
    obtain ⟨b,w,hw⟩ := normal hc hx z.val (show E.d z.val = C 0 by rw [E.d_cycle,map_zero])
    have hb := E.d_cycle z
    rw [hw,map_add,hc,E.sq,add_zero] at hb
    have hb' : D.d b = 0 := C_injective (hb.trans (map_zero C).symm)
    refine ⟨D.cls ⟨b,hb'⟩,?_⟩
    change E.cls (D.mapCycles E CAlgHom hc ⟨b,hb'⟩) = E.cls z
    rw [eq_comm,E.cls_eq_iff]
    exact ⟨w,by change _ = z.val - C b;rw [hw,add_sub_cancel_left]⟩

def cohom : D.H ≃ₐ[K] E.H := AlgEquiv.ofBijective _ (bijective hc hx)

end
end CharTwo.Local.ToralVariable
