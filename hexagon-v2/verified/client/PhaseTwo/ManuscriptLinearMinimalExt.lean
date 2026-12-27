import PhaseTwo.ManuscriptLinearMinimalDegrees
import PhaseTwo.ManuscriptLinearPresentation

/-! # The trace-eliminated GLₙ presentation in inverse-twisted self-Ext -/
namespace PhaseTwo.ManuscriptLate.LinearCone.Minimal
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
open Pf (Wanted)
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}
variable [CharP K 2]

open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo.ManuscriptLinearGroup (group)
open MvPolynomial (X)

variable (K) [IsAlgClosed K]

/-- The comparison isomorphism before trace elimination. -/
def comparison (n : ℕ) : AlgebraOf K n ≃ₐ[K] Untwist K (group K n).FirstExt :=
  ManuscriptLinearGroup.equiv K n _ (defining_ideal K n)

/-- The generator map with the chosen diagonal variable deleted. -/
def toExt (a : Fin n) : Free K a →ₐ[K] Untwist K (group K n).FirstExt :=
  (comparison K n).toAlgHom.comp (present K a)

def gen (a : Fin n) (i : Var a) : Untwist K (group K n).FirstExt := toExt K a (X i)

theorem toExt_onto (a : Fin n) : Function.Surjective (toExt K a) :=
  (comparison K n).surjective.comp (present_surjective a)

theorem toExt_kernel (a b : Fin n) :
    RingHom.ker (toExt K a) = reducedIdeal K a (rest b) := by
  rw [← present_kernel]
  ext x
  change comparison K n (present K a x) = 0 ↔ present K a x = 0
  exact (comparison K n).map_eq_zero_iff

theorem toExt_degree (a : Fin n) (d : ℕ) (x : Untwist K (group K n).FirstExt) :
    x ∈ Untwist.sub ((group K n).FirstExtq (2*d)) ↔
      ∃ p : Free K a, p.IsHomogeneous d ∧ toExt K a p = x := by
  obtain ⟨y,rfl⟩ := (comparison K n).surjective x
  rw [comparison,ManuscriptLinearGroup.degree]
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨substitute K a p,substitute_homogeneous a hp,?_⟩
    apply (comparison K n).injective.eq_iff.mpr
    let φ := Ideal.Quotient.mkₐ K (LinearCone.ideal K n)
    have he : φ (equation K (traceEq n (one_le a))) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [minimal_sufficient a]
      exact member (retain_trace a _)
    exact sub_retract φ _ he a p
  rintro ⟨p,hp,he⟩
  exact ⟨inject K a p,inject_homogeneous a hp,(comparison K n).injective he⟩

theorem gen_degree (a : Fin n) (i : Var a) :
    gen K a i ∈ Untwist.sub ((group K n).FirstExtq 2) :=
  (toExt_degree K a 1 _).mpr ⟨X i,MvPolynomial.isHomogeneous_X K _,rfl⟩

theorem gen_minimal (a : Fin n) (i : Var a) :
    gen K a i ∉ Algebra.adjoin K (gen K a '' {j | j ≠ i}) := by
  intro h
  let e := (comparison K n).symm
  let B := Algebra.adjoin K (generators K a '' {j | j ≠ i})
  have hg (j : Var a) : e (gen K a j) = generators K a j :=
    (comparison K n).symm_apply_apply _
  have hs : Algebra.adjoin K (gen K a '' {j | j ≠ i}) ≤ B.comap e.toAlgHom := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,hj,rfl⟩
    change e (gen K a j) ∈ B
    rw [hg]
    exact Algebra.subset_adjoin ⟨j,hj,rfl⟩
  have he : e (gen K a i) ∈ B := hs h
  rw [hg] at he
  exact minimal_generators a i he

end
end PhaseTwo.ManuscriptLate.LinearCone.Minimal
