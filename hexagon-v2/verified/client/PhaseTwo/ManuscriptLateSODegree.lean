import PhaseTwo.ManuscriptLateSOPresentation

/-! # Corollary 12.4, the ordinary grading and all higher minimal relation degrees -/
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

def scale : Free K alt a →ₐ[K] Polynomial (Free K alt a) :=
  aeval fun i => Polynomial.X * Polynomial.C (X i)

theorem scale_gen (i : Var alt a) :
    scale K alt a (X i) = Polynomial.C (X i) * Polynomial.X ^ 1 := by
  rw [scale,MvPolynomial.aeval_X,pow_one,mul_comm]

theorem scale_omit (i : Pf.Var a) : scale K alt a (omitV K alt a (X i)) =
    Polynomial.X * Polynomial.C (omitV K alt a (X i)) := by
  rw [omitV,MvPolynomial.aeval_X]
  split
  · rw [scale,MvPolynomial.aeval_X]
  rw [map_zero,map_zero,mul_zero]

theorem scale_eliminate (i : SpVar n) : scale K alt a (eliminate K alt a (X i)) =
    Polynomial.X * Polynomial.C (eliminate K alt a (X i)) := by
  rw [eliminate,AlgHom.comp_apply]
  by_cases hi : i ≠ Pf.pivot a
  · rw [Pf.sub_kept hi,scale_omit]
  rw [not_ne_iff.mp hi,Pf.sub_pivot,map_sum,map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hk : Pf.pivot j ≠ Pf.pivot a := mt Pf.pivot_inj.mp (mem_erase.mp hj).1
  rw [Pf.keepVar,dite_eq_left hk,scale_omit]

theorem scale_relation [CharP K 2] (q : Eqn n) :
    scale K alt a (relation K alt a q) =
      Polynomial.C (relation K alt a q) * Polynomial.X ^ Pf.degree q := by
  have he : (scale K alt a).comp (eliminate K alt a) =
      (Polynomial.mapAlgHom (eliminate K alt a)).comp (Pf.stretch K n) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,scale_eliminate,AlgHom.comp_apply,Pf.stretch_X]
    simp
  rw [relation,← AlgHom.comp_apply,he,AlgHom.comp_apply,Pf.stretch_eqn]
  simp

theorem retained_degrees (b : Fin n) (j : ℕ) (hj : 2 < j) :
    (∃ q, retained alt b q ∧ Pf.degree q = j) ↔
      (∃ k : ℕ, j = 2^k) ∧ 2*j ≤ n+1 := by
  constructor
  · rintro ⟨q,ht,he⟩
    cases q with
    | vec _ | mat _ _ _ => exact False.elim (hj.ne he)
    | coeff s hs hl =>
      change s = j at he
      subst s
      obtain ⟨k,hk,h⟩ := (show Pf.Wanted n j from ht.1.1)
      exact ⟨⟨k,hk⟩,h⟩
  rintro ⟨⟨k,hk⟩,h⟩
  exact ⟨.coeff j (by omega) (by omega),⟨⟨⟨k,hk,h⟩,show 2 ≤ j by omega⟩,trivial⟩,rfl⟩

theorem higher_minimal [CharP K 2] [IsAlgClosed K] (hn : 3 ≤ n) (b : Fin n) :
    Function.Surjective (present K alt a) ∧
    RingHom.ker (present K alt a) = relations K alt a (retained alt b) ∧
    (∀ i : Var alt a,
      scale K alt a (X i) = Polynomial.C (X i) * Polynomial.X ^ 1) ∧
    (∀ q, retained alt b q →
      scale K alt a (relation K alt a q) =
        Polynomial.C (relation K alt a q) * Polynomial.X ^ Pf.degree q ∧
      relation K alt a q ∉ relations K alt a (fun t => retained alt b t ∧ t ≠ q)) ∧
    (∀ j : ℕ, 2 < j → ((∃ q, retained alt b q ∧ Pf.degree q = j) ↔
      (∃ k : ℕ, j = 2^k) ∧ 2*j ≤ n+1)) :=
  ⟨present_onto K alt a,present_kernel K alt a b,scale_gen K alt a,
    fun q hq => ⟨scale_relation K alt a q,minimal K alt a hn b hq⟩,retained_degrees alt b⟩

end
end PhaseTwo.ManuscriptLate.SO
