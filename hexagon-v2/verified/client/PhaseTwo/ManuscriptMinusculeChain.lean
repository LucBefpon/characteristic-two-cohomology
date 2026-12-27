import PhaseTwo.ManuscriptMinusculeRoot

/-!
# Minuscule descents by simple normalized representatives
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

/-- The vectors reached by simple lowering steps starting at the principal minor. -/
inductive Chain (p : d.RootGroups) (lam : F.P) (f : A) : F.P → A → Prop where
| start : Chain p lam f lam f
| step {a μ : F.P} {x : A} (ha : a ∈ simpleRoots d.roots)
    (hμ : pair μ (d.coroot a) = 1) (h : Chain p lam f μ x) :
    Chain p lam f (μ-a) (G.regularL (p.root a (mem_simpleRoots.mp ha).1).n x)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Chain.weyl (h : Chain p lam f μ x) : μ ∈ weylOrbit d lam := by
  induction h with
  | start => exact mem_weylOrbit_self _ _
  | @step a μ x ha hμ h ih =>
    have := apply_mem_weylOrbit d ih (d.reflection_mem a (mem_simpleRoots.mp ha).1)
    rwa [d.reflection_apply,hμ,one_smul] at this

theorem Chain.weight (red : G.Reductive) (hm : IsMinuscule d lam)
    (hf : F.Minor lam f) (h : Chain p lam f μ x) :
    x ∈ d.inducedSpace lam ∧ x ∈ d.weights.eig G.regularL μ := by
  induction h with
  | start =>
    refine ⟨hf.induced (G.separating_of_smooth red.smooth),?_⟩
    rintro _ ⟨t,rfl⟩
    change G.regularL _ f = F.T.χ lam _ • f
    rw [F.T.χ_apply,minor_unique red F d hf (principalMinor_spec red F d lam (dominant hm))]
    exact principalMinor_left_torus red F d (dominant hm) t
  | @step a μ x ha hμ h ih =>
    refine ⟨d.inducedSpace_stable lam _ _ ih.1,?_⟩
    have := (p.root a (mem_simpleRoots.mp ha).1).implements.weight ih.2
    rwa [d.reflection_apply,hμ,one_smul] at this

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem twice (r : d.Root a) (x : A) : G.regularL r.n (G.regularL r.n x) = x := by
  rw [← mul_apply_eq_comp,← map_mul,show r.n*r.n = 1 by
    exact (congrArg (· * r.n) r.inv.symm).trans (inv_mul_cancel _), map_one,one_apply_eq_self]

end
end PhaseTwo.ManuscriptMinuscule
