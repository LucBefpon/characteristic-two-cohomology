import PhaseTwo.ManuscriptEarlyClassTop
import PhaseTwo.ManuscriptEarlyClassReduction

/-! # Conjugation-invariant representatives of orbit sums for the Herpel implication in Corollary 10.5 -/

namespace PhaseTwo.Manuscript.ClassFunctions
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem triangular (red : G.Reductive) (d : F.Data) : Triangular d := by
  intro a ha
  let := d.nabla_any_finite red a
  let e := Module.finBasis K (d.nabla a)
  let V := d.costandard red a
  refine ⟨coeffs V e d,trace V e,represents_trace V e d,top_coeff red ha e,?_⟩
  intro b hb hne
  rw [coeffs_apply]
  exact Finset.sum_eq_zero fun i _ =>
    (congrArg (e.coord i) (proj_off red (e i) hb hne)).trans (map_zero _)

/-- A finite set of characters stable under simple reflections has an
orbit sum which lifts to a conjugation-invariant regular function. The
argument uses traces of costandards in the given characteristic. -/
theorem lift (red : G.Reductive) (d : F.Data) (S : Finset F.P)
    (hs : ∀ a ∈ simpleRoots d.roots, ∀ b ∈ S, d.rootReflection a b ∈ S) :
    ∃ f : A, (∀ g h : G.Point K, (g*h*g⁻¹).eval f = h.eval f) ∧
      ∀ t, (F.T.τ t).eval f = ∑ a ∈ S, (Lattice.character a t : K) := by
  classical
  let p : F.P →₀ K := Finsupp.onFinset S (fun a => if a ∈ S then 1 else 0)
    (fun a h => by by_contra ha; exact h (ite_eq_right ha))
  have hp : Invariant d p := by
    intro a ha b
    have he : d.rootReflection a b ∈ S ↔ b ∈ S := by
      refine ⟨fun h => ?_,hs a ha b⟩
      have h' := hs a ha _ h
      rwa [reflection_twice ha b] at h'
    simp only [p,Finsupp.onFinset_apply,he]
  let n := S.sup (fun a => (d.height a).toNat) + 1
  have hS : p.support ⊆ S := by
    intro a ha
    by_contra hn
    exact (Finsupp.mem_support_iff.mp ha) (ite_eq_right hn)
  obtain ⟨f,hf⟩ := reduce_height red (triangular red d) p hp n (fun a ha => by
    have h := Finset.le_sup (f := fun b => (d.height b).toNat) (hS ha)
    dsimp only [n]
    omega)
  refine ⟨f,hf.1,fun t => ?_⟩
  rw [hf.2,evaluate_sum t p S hS]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [show p a = 1 from ite_eq_left ha,smul_eq_mul,mul_one]

end
end PhaseTwo.Manuscript.ClassFunctions
