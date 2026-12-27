import PhaseTwo.ManuscriptMinusculeInitial
import PhaseTwo.ManuscriptMinusculeMinimum

/-!
# A shortest positive expression has nonzero top coefficient
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c μ lam ν : F.P} {x y f : A}

open Polynomial
variable (u : ↥d.roots → K) 

variable {l : List ↥d.roots} {n : ℕ}
section
omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
theorem coeff_step (i : ↥d.roots) (l : List ↥d.roots) (n : ℕ) (μ ν : F.P) :
    (series u ν (i::l) μ).coeff (n+1) = (series u ν l μ).coeff (n+1) +
      if pair μ (d.coroot i.val) = 1 then u i * (series u ν l (μ-i.val)).coeff n else 0 := by
  rw [series,coeff_add]
  split_ifs
  · rw [mul_assoc,coeff_C_mul,coeff_X_mul]
  rw [coeff_zero]

theorem coeff_zero (i : ↥d.roots) (l : List ↥d.roots) (μ ν : F.P) :
    (series u ν (i::l) μ).coeff 0 = (series u ν l μ).coeff 0 := by
  rw [series,coeff_add]
  split_ifs
  · rw [mul_assoc,coeff_C_mul,coeff_X_mul_zero,mul_zero,add_zero]
  rw [Polynomial.coeff_zero,add_zero]

theorem too_high (μ ν : F.P) (hn : l.length < n) : (series u ν l μ).coeff n = 0 := by
  induction l generalizing n μ with
  | nil =>
    rw [series]
    split_ifs
    · rw [coeff_one,ite_eq_right (by simp only [List.length_nil] at hn; omega)]
    rw [Polynomial.coeff_zero]
  | cons i l ih =>
    rw [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [coeff_step,ih _ (by omega),ih _ (by omega),mul_zero,ite_self,zero_add]


end

omit [Algebra.FiniteType K A] in
theorem top_coeff (hp : Pinned p) (hm : IsMinuscule d lam)
    (hμ : μ ∈ weylOrbit d lam) (hν : ν ∈ weylOrbit d lam)
    (h : Minimum d μ ν l.length) (hs : total l = μ-ν) :
    (series (fun _ : ↥d.roots => (1 : K)) ν l μ).coeff l.length = 1 := by
  induction l generalizing μ with
  | nil =>
    have he : μ = ν := sub_eq_zero.mp hs.symm
    simp [series,he]
  | cons i l ih =>
    have he := h.head hp hm hμ hν hs
    have hw := apply_mem_weylOrbit d hμ (d.reflection_mem _ i.property)
    rw [d.reflection_apply,he,one_smul] at hw
    have ht : total l = μ - i.val - ν := by
      rw [total_cons] at hs
      rw [← add_sub_cancel_left i.val (total l),hs]
      abel
    rw [List.length_cons,coeff_step,ite_eq_left he,too_high _ _ _ (by omega),
      zero_add,one_mul]
    exact ih hw (h.tail i) ht

end
end PhaseTwo.ManuscriptMinuscule
