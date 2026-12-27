import LeviCheck.Canonical
import CharTwo.HighestCoefficients

/-!
# Trace evaluation on the upper cell

The squarefree part of a torus-fixed splitting section is supported only
at the full product of the positive root variables. Thus multiplying the
section by an arbitrary regular function and tracing recovers its value
at the identity.
-/
namespace PhaseTwo.ManuscriptProduct
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular MvPolynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {q : d.SectionData} {a b : F.P} {x y z : A}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem complement_zero (hp : d.PositiveHeights) {i j : ↥d.roots →₀ ℕ}
    (ht : i+j = topIndex ↥d.roots)
    (hi : Polar.weight (fun c : d.roots => c.val) i = d.rootSum) : j = 0 := by
  let f := fun c : d.roots => c.val
  have hu : Polar.weight f (topIndex ↥d.roots) = d.rootSum := by
    simp only [Polar.weight,top_apply,Nat.cast_one,one_smul]
    exact Finset.sum_coe_sort d.roots (fun i => i)
  have he : Polar.weight f j = 0 := by
    apply add_left_cancel (a := Polar.weight f i)
    rw [← Polar.weight_add,ht,hu,add_zero]
    exact hi.symm
  have hv := congrArg d.linearHeight he
  simp only [Polar.weight,map_sum,map_smul,smul_eq_mul,map_zero] at hv
  have hn (c : d.roots) : 0 < d.linearHeight (f c) := hp _ c.property
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
    mul_nonneg (Int.natCast_nonneg (j c)) (hn c).le)).mp hv
  ext c
  have := (mul_eq_zero.mp (hh c (Finset.mem_univ c))).resolve_right (hn c).ne'
  simpa only [Nat.cast_eq_zero,Finsupp.zero_apply] using this

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem top_mul (hp : d.PositiveHeights) {p : MvPolynomial ↥d.roots K}
    (hc : Polar.Covariant (fun c : d.roots => c.val) d.rootSum p)
    (r : MvPolynomial ↥d.roots K) :
    (p*r).coeff (topIndex _) = p.coeff (topIndex _) * r.coeff 0 := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (topIndex _,0)
    (Finset.mem_antidiagonal.mpr (add_zero _))]
  rintro ⟨i,j⟩ hne h
  have hij : i+j = topIndex _ := Finset.mem_antidiagonal.mp hne
  by_cases hz : p.coeff i = 0
  · exact mul_eq_zero_of_left hz _
  have hj := complement_zero hp hij (hc.support (mem_support_iff.mpr hz))
  exact (h (Prod.ext (by simpa only [hj,add_zero] using hij) hj)).elim

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem constant (r : d.RootGroups) (x : A) :
    (r.upperChart x).coeff 0 = G.ε x := by
  have hu : r.upperWord 0 = 1 := by
    apply List.prod_eq_one
    rintro _ hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact (r.root i.val i.property).plus.zero
  have hv := r.upperChart_at x 0
  rwa [aeval_zero,Algebra.algebraMap_self_apply,constantCoeff_eq,hu,G.regular_one] at hv

theorem trace_value (h : q.parameters.RootSpaces) (x : A) :
    G.ε (q.parameters.traceOp x) = (q.parameters.upperChart x).coeff (topIndex _) := by
  rw [← constant q.parameters,h.trace_on_chart q.separates,← constantCoeff_eq,map_pow,
    constantCoeff_eq,cartier_const]
  apply (root K 1).injective
  exact root_pow 1 _

theorem recover (h : q.parameters.RootSpaces) (hz : z ∈ d.inducedSpace d.rootSum)
    (hw : z ∈ d.weights.eig G.regularL 0) (ht : q.parameters.traceOp z = 1) (x : A) :
    G.ε (q.parameters.traceOp (z*x)) = G.ε x := by
  have hc := q.parameters.upper_homogeneous hz hw
  rw [sub_zero] at hc
  rw [trace_value h,map_mul,top_mul q.positive hc,← trace_value h,ht,map_one,
    one_mul,constant]

theorem recover_at (h : q.parameters.RootSpaces) (hz : z ∈ d.inducedSpace d.rootSum)
    (hw : z ∈ d.weights.eig G.regularL 0) (ht : q.parameters.traceOp z = 1)
    (g : G.Point K) (x : A) :
    g.eval (q.parameters.traceOp (G.regularL g z*x)) = g.eval x := by
  have eq (a : A) : g.eval a = G.ε (G.regularL g⁻¹ a) := by
    rw [← G.regular_one,G.regular_left,inv_inv,mul_one,G.regular_apply]
  rw [eq,← q.parameters.trace_left q.separates,G.regularL_apply,map_mul,
    ← G.regularL_apply,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,
    one_apply_eq_self,recover h hz hw ht,eq x]
  rfl

end
end PhaseTwo.ManuscriptProduct
