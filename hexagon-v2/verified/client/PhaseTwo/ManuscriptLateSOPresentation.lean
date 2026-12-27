import PhaseTwo.ManuscriptLateSOEliminate

/-! # Corollary 12.4, minimal presentations of the two ordinary full cones -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open Pf (Eqn Polys pivot equation retain reducedEqn substitute inject)
open MvPolynomial (X aeval)
variable {a b : Fin n}

variable (K alt a)
abbrev project := Ideal.Quotient.mkₐ K (locusIdeal K n n alt)

def present : Free K alt a →ₐ[K] Locus K n n alt :=
  (project K alt).comp (includeVars K alt a)

variable [CharP K 2]

theorem minimal (hn : 3 ≤ n) (b : Fin n) {q : Eqn n} (hq : retained alt b q) :
    relation K alt a q ∉ relations K alt a (fun t => retained alt b t ∧ t ≠ q) := by
  have h : relations K alt a (fun t => retained alt b t ∧ t ≠ q) ≤
      (Pf.reducedIdeal K a (fun t => Pf.rest b t ∧ t ≠ q)).comap (putV K alt a).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨t,⟨ht,he⟩,rfl⟩
    change putV K alt a (relation K alt a t) ∈ Pf.reducedIdeal K a (fun t => Pf.rest b t ∧ t ≠ q)
    rw [put_relation K alt a ht.2]
    exact Ideal.subset_span ⟨t,⟨ht.1,he⟩,rfl⟩
  intro hm
  apply Pf.minimal_relations (K := K) hn a b hq.1
  rw [← put_relation K alt a hq.2]
  exact h hm

variable [IsAlgClosed K]

theorem omit_retract (z : Pf.Free K a) :
    present K alt a (omitV K alt a z) = project K alt (inject K a z) := by
  have h : (present K alt a).comp (omitV K alt a) = (project K alt).comp (inject K a) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : keep alt i.val
    · rw [AlgHom.comp_apply,present,AlgHom.comp_apply,includeVars,AlgHom.comp_apply,put_omit K alt a i hi]
      rfl
    rw [AlgHom.comp_apply,omitV,MvPolynomial.aeval_X,dite_eq_right hi,map_zero,AlgHom.comp_apply,
      inject,MvPolynomial.aeval_X]
    symm
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [full]
    apply le_sup_right (a := Pf.presentation K n)
    apply Ideal.subset_span
    obtain ⟨i,hne⟩ := i
    change ¬ keep alt i at hi
    cases i with
    | mat _ _ _ => exact False.elim (hi trivial)
    | vec j => exact ⟨Bool.eq_true_of_not_eq_false hi,j,rfl⟩
  exact DFunLike.congr_fun h z

theorem elimination (z : Polys K n) :
    present K alt a (eliminate K alt a z) = project K alt z := by
  rw [eliminate,AlgHom.comp_apply,omit_retract]
  apply Pf.sub_retract (project K alt) (Pf.one_le a)
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [full,Pf.minimal_sufficient a]
  apply le_sup_left (a := Pf.ideal K (retain a))
  exact Pf.member (Pf.retain_trace a _)

theorem present_onto : Function.Surjective (present K alt a) := by
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (locusIdeal K n n alt) y
  exact ⟨eliminate K alt a z,elimination K alt a z⟩

theorem reduced_full (b : Fin n) :
    locusIdeal K n n alt ≤ (relations K alt a (retained alt b)).comap (eliminate K alt a).toRingHom := by
  rw [full,Pf.minimal_sufficient b]
  apply sup_le
  · apply Ideal.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    change relation K alt a q ∈ relations K alt a (retained alt b)
    by_cases h : active alt q
    case neg => rw [inactive_eq K alt a h]; exact zero_mem _
    by_cases hd : 2 ≤ Pf.degree q
    · exact Ideal.subset_span ⟨q,⟨⟨hq,hd⟩,h⟩,rfl⟩
    have he : q = Pf.traceEq n (Pf.one_le b) := by
      cases q with
      | vec _ | mat _ _ _ => exact False.elim (hd le_rfl)
      | coeff s hs _ =>
        change ¬2 ≤ s at hd
        have : s = 1 := by omega
        subst s
        rfl
    rw [he,relation,eliminate,AlgHom.comp_apply,Pf.sub_trace,map_zero]
    exact zero_mem _
  apply Ideal.span_le.mpr
  rintro _ ⟨rfl,i,rfl⟩
  change eliminate K true a (spGenV K n i) ∈ relations K true a (retained true b)
  rw [elim_vec]
  exact zero_mem _

theorem present_kernel (b : Fin n) :
    RingHom.ker (present K alt a) = relations K alt a (retained alt b) := by
  apply le_antisymm
  · intro z hz
    have hi : includeVars K alt a z ∈ locusIdeal K n n alt :=
      Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [← elim_include K alt a z]
    exact reduced_full K alt a b hi
  apply Ideal.span_le.mpr
  rintro _ ⟨q,hq,rfl⟩
  change present K alt a (eliminate K alt a (equation K q)) = 0
  rw [elimination]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [full,Pf.minimal_sufficient b]
  apply le_sup_left (a := Pf.ideal K (retain b))
  exact Pf.member hq.1.1

end
end PhaseTwo.ManuscriptLate.SO
