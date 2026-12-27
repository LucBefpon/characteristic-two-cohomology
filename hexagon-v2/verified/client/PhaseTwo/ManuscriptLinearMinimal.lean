import PhaseTwo.ManuscriptLinearMinimalExt

/-! # The precise scalar rule and minimal cohomology presentation for GLₙ -/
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

/-- Exact scalar selection, allowing even the higher characteristic
coefficients when testing the necessity of a chosen one. -/
theorem scalar_iff {s : ℕ} (hs : 1 ≤ s) (h : s ≤ n) :
    glCharCoeff K n s ∉ generated K (fun q => q ≠ .coeff s hs h) ↔
      ∃ r : ℕ, s = 2^r ∧ 2*s ≤ n+1 := by
  refine ⟨fun hn => ?_,fun hw => necessary_scalar hw⟩
  by_contra hw
  apply hn
  have he : LinearCone.ideal K n ≤ generated K (fun q => q ≠ .coeff s hs h) := by
    apply Ideal.span_le.mpr
    rintro _ (⟨i,j,rfl⟩|⟨j,hj,rfl⟩)
    · exact member (F := fun q => q ≠ .coeff s hs h) (q := .mat i j) (by simp)
    refine member (F := fun q => q ≠ .coeff s hs h) (q := .coeff j hj.bounds.1 hj.bounds.2) ?_
    intro hq
    obtain rfl := Eqn.coeff.inj hq
    exact hw hj
  apply he
  rw [← scalar_rule]
  exact Ideal.subset_span (.inr ⟨s,hs,h,rfl⟩)

variable (K) [IsAlgClosed K]

/-- TeX 4018–4034. Both choices are arbitrary. The generator deleted
by the trace is indexed by `a` and the omitted diagonal entry of the
square by `b`. Polynomial degree one has cohomological degree two. -/
theorem minimal_presentation (hn : 3 ≤ n) (a b : Fin n) :
    Function.Surjective (toExt K a) ∧
    RingHom.ker (toExt K a) = reducedIdeal K a (rest b) ∧
    (∀ d : ℕ, (group K n).FirstExtq (2*d+1) = ⊥) ∧
    (∀ (d : ℕ) (x : Untwist K (group K n).FirstExt),
      x ∈ Untwist.sub ((group K n).FirstExtq (2*d)) ↔
        ∃ p : Free K a, p.IsHomogeneous d ∧ toExt K a p = x) ∧
    (∀ i : Var a, gen K a i ∈ Untwist.sub ((group K n).FirstExtq 2) ∧
      gen K a i ∉ Algebra.adjoin K (gen K a '' {j | j ≠ i})) ∧
    (∀ q, rest b q → (reducedEqn K a q).IsHomogeneous (degree q) ∧
      reducedEqn K a q ∉ reducedIdeal K a (fun t => rest b t ∧ t ≠ q)) :=
  ⟨toExt_onto K a,toExt_kernel K a b,ManuscriptLinearGroup.odd_zero K n,toExt_degree K a,
    fun i => ⟨gen_degree K a i,gen_minimal K a i⟩,
    fun q hq => ⟨reduced_homogeneous a q,minimal_relations hn a b hq⟩⟩

end
end PhaseTwo.ManuscriptLate.LinearCone.Minimal
