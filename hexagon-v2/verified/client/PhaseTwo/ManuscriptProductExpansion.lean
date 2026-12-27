import PhaseTwo.ManuscriptProductDiagonal

/-!
# Expansion across the relative Frobenius

Write the product of z and an arbitrary doubled section as a sum of
sections of the root sum times squares of sections of the original
weight. The expansion uses only evaluation and Cartier trace.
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

theorem expansion (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing)
    (hz : z ∈ d.inducedSpace d.rootSum) (ht : q.parameters.traceOp z = 1)
    (hw : z ∈ d.weights.eig G.regularL 0)
    (hy : y ∈ d.inducedSpace d.rootSum) (hl : y ∈ d.weights.eig G.regularL (-d.rootSum))
    (hs : z^2 = q.highestRho h * y)
    (hx : x ∈ d.inducedSpace (a+a)) :
    ∃ (m : ℕ) (s v : Fin m → A), (∀ i, s i ∈ d.inducedSpace d.rootSum) ∧
      (∀ i, v i ∈ d.inducedSpace a) ∧ z*x = ∑ i, (v i)^2 * s i := by
  obtain ⟨m,s,t,h₁,h₂,he⟩ := diagonal red h hr hc hy hl hz hs
  choose v hv hv' using fun i => h.trace_root hc q.separates red.smooth
    (inducedSpace_mul (h₂ i) hx)
  refine ⟨m,s,v,h₁,hv,upper_ext q (inducedSpace_mul hz hx) ?_ ?_⟩
  · refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_comm,sq]
    exact inducedSpace_mul (h₁ i) (inducedSpace_mul (hv i) (hv i))
  intro g hg
  have hh := congrArg (fun u : A => g.eval (q.parameters.traceOp (u*x))) (he g hg)
  rw [smul_mul_assoc,map_smul,map_smul,smul_eq_mul,recover_at h hz hw ht,
    Finset.sum_mul,map_sum,map_sum] at hh
  rw [map_mul,hh,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_mul_assoc,map_smul,map_smul,smul_eq_mul,map_mul g.eval,hv',mul_comm]

open scoped Pointwise

theorem contract (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing)
    (hz : z ∈ d.inducedSpace d.rootSum) (ht : q.parameters.traceOp z = 1)
    (hw : z ∈ d.weights.eig G.regularL 0)
    (hy : y ∈ d.inducedSpace d.rootSum) (hl : y ∈ d.weights.eig G.regularL (-d.rootSum))
    (hs : z^2 = q.highestRho h * y)
    (hx : x ∈ d.inducedSpace (a+a) * d.inducedSpace (b+b)) :
    ∃ v ∈ d.inducedSpace a * d.inducedSpace b, v^2 = q.parameters.traceOp (z*x) := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro f hf g hg
    obtain ⟨m,s,v,h₁,h₂,he⟩ := expansion red h hr hc hz ht hw hy hl hs hf
    choose t ht₁ ht₂ using fun i => h.trace_root hc q.separates red.smooth
      (inducedSpace_mul (h₁ i) hg)
    refine ⟨∑ i, v i * t i,Submodule.sum_mem _ fun i _ =>
      Submodule.mul_mem_mul (h₂ i) (ht₁ i),?_⟩
    rw [← mul_assoc,he,Finset.sum_mul,map_sum,sum_squares K]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_pow,ht₂,mul_assoc,q.parameters.trace_semi]
  intro f g hf hg
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  exact ⟨u+v,Submodule.add_mem _ hu hv,by rw [AffineGroup.add_sq K,he,he',mul_add,map_add]⟩

theorem descend_square (red : G.Reductive) (d : F.Data)
    (hx : x^2 ∈ d.inducedSpace (a+a) * d.inducedSpace (b+b)) :
    x ∈ d.inducedSpace a * d.inducedSpace b := by
  let := red.domain
  let := G.coordinate_char
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let q := rank.sectionData hr red
  have h : q.parameters.RootSpaces := rank.spaces hr
  obtain ⟨z,hz,ht,hw,y,hy,hl,hs⟩ :=
    LeviCheck.Canonical.exists_extremal_square red d q h hr rank.central
  obtain ⟨v,hv,he⟩ := contract red h hr rank.central hz ht hw hy hl hs hx
  rw [mul_comm,q.parameters.trace_semi,ht,mul_one] at he
  rwa [show x = v from frobenius_inj A 2 he.symm]

end
end PhaseTwo.ManuscriptProduct
