import PhaseTwo.ManuscriptProductSocle
import PhaseTwo.SpanOpposite

/-!
# The lowest coefficient and reversal of upper unipotent arguments

Use the principal minor at the full positive-root sum. Its translate
by the longest representative is fixed by inversion. This gives
reversal for the trace-one section on the whole upper subgroup.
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

theorem top_minor (red : G.Reductive) (h : q.parameters.RootSpaces) :
    F.Minor d.rootSum (q.highestRho h) := by
  have hd : d.Dominant d.rootSum := (q.rho_mem h).2
  have hm := principalMinor_spec red F d _ hd
  have he : principalMinor red F d d.rootSum hd = q.highestRho h :=
    q.topSection_unique (q.rhoIndex h) (hm.induced q.separates) (SectionData.on_upper_minor hm)
  rwa [he] at hm

theorem reversed (red : G.Reductive) (h : q.parameters.RootSpaces) (g : G.Point K) :
    g⁻¹.eval (G.regularL q.representative.n (q.highestRho h)) =
    g.eval (G.regularL q.representative.n (q.highestRho h)) := by
  have hf := top_minor red h
  have ho := PhaseTwo.Span.opposite_minor q.representative red (q.rho_mem h).2 hf
  rw [q.sum_opposite] at ho
  have eq := minor_unique red F d ho hf
  have ht := PhaseTwo.Span.opp_eval q.representative (q.highestRho h)
    (q.representative.n⁻¹*g)
  rw [eq,PhaseTwo.Span.oppPoint,mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right,
    q.representative.inv] at ht
  rw [← G.regular_apply,← G.regular_apply,G.regular_left,G.regular_left,q.representative.inv]
  exact ht.symm

omit [Algebra.FiniteType K A] in
theorem lowest_scalar (h : q.parameters.RootSpaces) (hy : y ∈ d.inducedSpace d.rootSum)
    (hw : y ∈ d.weights.eig G.regularL (-d.rootSum)) :
    ∃ c : K, y = c • G.regularL q.representative.n (q.highestRho h) := by
  let n := q.representative.n
  let r := q.highestRho h
  let x := G.regularL n y
  let c := G.ε x
  have hv : x ∈ d.weights.eig G.regularL d.rootSum := by
    have hm := q.representative.weight hw
    rwa [map_neg,q.sum_opposite] at hm
  have ht : r ∈ d.weights.eig G.regularL d.rootSum :=
    (q.topSection_high (q.rhoIndex h)).1
  have he : x = c • r := by
    apply sub_eq_zero.mp
    by_contra hn
    have hm : x-c • r ∈ G.m^1 := by
      have hu : G.ε r = 1 := (G.regular_one r).symm.trans (q.topSection_one (q.rhoIndex h))
      rw [pow_one,G.mem_m,map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_eq_zero]
    have hs := (d.inducedSpace d.rootSum).sub_mem (d.inducedSpace_stable _ n _ hy)
      (Submodule.smul_mem _ c (q.highestRho_mem h))
    have hw' := Submodule.sub_mem _ hv (Submodule.smul_mem _ c ht)
    have := inducedSpace_eig_order q.big (q.parameters.contracts q.positive) hs hw' hn hm
    omega
  have hnn : n*n = 1 := by
    have := inv_mul_cancel n
    rwa [show n⁻¹ = n from q.representative.inv] at this
  have hh := congrArg (G.regularL n) he
  rw [show x = _ from rfl,← mul_apply_eq_comp,← map_mul,hnn,map_one,one_apply_eq_self,map_smul] at hh
  exact ⟨c,hh⟩

theorem upper_reverse (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hy : y ∈ d.inducedSpace d.rootSum) (hw : y ∈ d.weights.eig G.regularL (-d.rootSum))
    (hs : z^2 = q.highestRho h * y) {g : G.Point K} (hg : g ∈ F.U) :
    g⁻¹.eval z = g.eval z := by
  obtain ⟨c,rfl⟩ := lowest_scalar h hy hw
  apply frobenius_inj K 2
  rw [frobenius_def,frobenius_def,← map_pow,← map_pow,hs,map_mul,map_mul,
    map_smul,map_smul,reversed red h]
  have eq (u : G.Point K) (hu : u ∈ F.U) : u.eval (q.highestRho h) = 1 :=
    q.topSection_at_upper (q.rhoIndex h) hu
  rw [eq _ hg,eq _ (unipotents_inv hg)]

theorem upper_product (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing) (hy : y ∈ d.inducedSpace d.rootSum)
    (hw : y ∈ d.weights.eig G.regularL (-d.rootSum)) (hs : z^2 = q.highestRho h * y)
    {u : G.Point K} (hu : u ∈ F.U) :
    ∃ s ∈ d.inducedSpace d.rootSum, ∀ g ∈ F.U, g.eval s = g.eval z * u.eval (G.regularL g z) := by
  obtain ⟨c,he⟩ := lowest_scalar h hy hw
  let n := q.representative.n
  obtain ⟨v,hv,hsq,_⟩ := q.highestRho_square h hr hc red.smooth (n⁻¹*u*n)
  refine ⟨c • G.regularL n v,Submodule.smul_mem _ _ (d.inducedSpace_stable _ _ _ hv),?_⟩
  intro g hg
  have hu' := h.upper_mul _ (unipotents_inv hg) _ hu
  have eq (k : G.Point K) (hk : k ∈ F.U) :
      k.eval z ^ 2 = c * (n⁻¹*k).eval (q.highestRho h) := by
    have hr' : k.eval (q.highestRho h) = 1 := q.topSection_at_upper (q.rhoIndex h) hk
    rw [← map_pow,hs,he,map_mul,hr',one_mul,map_smul,smul_eq_mul,
      ← G.regular_apply,G.regular_left]
    rfl
  rw [← G.regular_apply (G.regularL g z),G.regular_left,G.regular_apply,
    ← upper_reverse red h hy hw hs hu',mul_inv_rev,inv_inv]
  apply frobenius_inj K 2
  rw [frobenius_def,frobenius_def,map_smul,smul_eq_mul,mul_pow,mul_pow,eq _ hg,
    eq _ (h.upper_mul _ (unipotents_inv hu) _ hg),← G.regular_apply (G.regularL n v),
    G.regular_left,G.regular_apply,← map_pow,hsq,map_mul,
    ← G.regular_apply (G.regularL _ _),G.regular_left,
    show (n⁻¹*u*n)⁻¹ * (n⁻¹*g) = n⁻¹*(u⁻¹*g) by group,G.regular_apply]
  ring

end
end PhaseTwo.ManuscriptProduct
