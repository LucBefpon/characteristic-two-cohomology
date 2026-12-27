import PhaseTwo.ManuscriptProduct

/-!
# A trace pairing for separating orbit closures in Theorem 8.6

At weight (2^e − 1)ρ the diagonal section is nondegenerate.  Iterate
the Cartier trace on a relation, using the trace-one formula at each
translated flag.  Only the simply connected semisimple cover will
need an integral half-sum.
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


omit [CharP K 2] [Algebra.FiniteType K A] in
theorem section_pow (hx : x ∈ d.inducedSpace ρ) (n : ℕ) :
    x ^ n ∈ d.inducedSpace (n • ρ) := by
  induction n with
  | zero => rw [zero_smul,pow_zero];exact inducedSpace_one
  | succ n ih => rw [add_smul,one_smul,pow_succ]; exact inducedSpace_mul ih hx

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem section_constant (p : d.SectionData) (hx : x ∈ d.inducedSpace 0) (g : G.Point K) :
    g.eval x = G.ε x := by
  have h : x - G.ε x • (1 : A) = 0 := by
    refine inducedSpace_zero p.big (p.parameters.contracts p.positive) p.representative
      (p.opposes.reverses p.representative)
      ((d.inducedSpace 0).sub_mem hx (Submodule.smul_mem _ _ inducedSpace_one)) (n := 1) ?_ ?_
    · rw [d.height_zero]; decide
    rw [pow_one,G.mem_m,map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self]
  simpa only [map_smul,map_one,smul_eq_mul,mul_one] using congrArg g.eval (sub_eq_zero.mp h)

/-- The two extremal sections and evaluation by a translated trace. -/
structure Pairing (q : d.SectionData) (ρ : F.P) (r s : A) : Prop where
  twice : ρ + ρ = d.rootSum
  minor : F.Minor ρ r
  opposite : ∃ c : K, c ≠ 0 ∧ s = c • G.regularL q.representative.n r
  recover : ∀ (g : G.Point K) (x : A),
    g.eval (q.parameters.traceOp (G.regularL g s * x)) = g.eval x

omit [Algebra.FiniteType K A] in
theorem Pairing.section (b : Pairing q ρ r s) : s ∈ d.inducedSpace ρ := by
  obtain ⟨c,_,rfl⟩ := b.opposite
  exact Submodule.smul_mem _ c (d.inducedSpace_stable ρ _ _ (b.minor.induced q.separates))

def index (e : ℕ) := 2^e - 1

theorem index_succ (e : ℕ) : index (e+1) = index e + index e + 1 := by
  have h : 0 < (2:ℕ)^e := by positivity
  unfold index
  rw [pow_succ]
  omega

theorem Pairing.step (b : Pairing q ρ r s) (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (e : ℕ) (g : G.Point K)
    (hx : x ∈ d.inducedSpace (index (e+1) • ρ)) :
    ∃ y ∈ d.inducedSpace (index e • ρ),
      (G.regularL g (s ^ index e) * y)^2 =
        q.parameters.traceOp (G.regularL g (s ^ index (e+1)) * x) ∧
      (g.eval y)^2 = g.eval x := by
  have hs := inducedSpace_mul (d.inducedSpace_stable _ g _ b.section) hx
  rw [index_succ,add_smul,add_smul,one_smul] at hs
  have ht : ρ + ((index e • ρ + index e • ρ) + ρ) =
      d.rootSum + (index e • ρ + index e • ρ) := by rw [← b.twice]; abel
  have hu : G.regularL g s * x ∈ d.inducedSpace (d.rootSum + (index e • ρ + index e • ρ)) := by
    rwa [ht] at hs
  obtain ⟨y,hy,he⟩ := h.trace_root hc q.separates red.smooth hu
  refine ⟨y,hy,?_,?_⟩
  · rw [index_succ,pow_succ s,pow_add,←sq,G.regularL_apply g ((s ^ index e) ^ 2 * s),
      map_mul (Arc.leftPull g),map_pow (Arc.leftPull g),mul_assoc,q.parameters.trace_semi,mul_pow,he]
    rfl
  · rw [←map_pow,he,b.recover]

end
end PhaseTwo.ManuscriptEmbedding.Lift
