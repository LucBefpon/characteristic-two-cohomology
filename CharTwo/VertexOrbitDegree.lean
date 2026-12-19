import CharTwo.VertexOrbitTranslate
import CharTwo.ArcDegrees

/-!
# Characterizing the full cohomological grading by right translation

At an arbitrary orbit point the dilation formula follows by equivariance
on the left. For the converse, injectivity pulls a right eigenfunction
identity back to a finite sum of cohomological components. Projecting
and separating integral powers forces each component of another degree
to vanish, including in degree zero.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- The right character in the Lie row of the orbit theorem. -/
def Flag.Data.EtaDegree (d : F.Data) (q : ℕ) (a : A) : Prop :=
  ∀ (g : G.Point K) (z : Kˣ), (g * (F.T.τ (cocharacter d.η z))⁻¹).eval a =
    (z : K)^(2*q) * g.eval a

namespace Arc
variable (c : G.Arc K) (s : G.Smooth)

omit [IsAlgClosed K] in
theorem pullCup_left (g : G.Point K) (x : G.H) :
    c.pullCup s (actH g x) = G.regularL g (c.pullCup s x) := by
  change (G.coneAction s).orbitAt c.coneVelocity (G.evalH (actH g x)) = _
  rw [←G.cup_act,←AlgebraAction.Equivariant.on_act (G.evalH_rational s),AlgebraAction.orbitAt_act]
  rfl

theorem pullCup_eta (sc : c.Scales d) {q : ℕ} {x : G.H} (hx : x ∈ G.Hq q) :
    d.EtaDegree q (c.pullCup s x) := by
  let := s.reduced
  intro g z
  have h := c.pullCup_scale d s sc (actH_graded g⁻¹ hx) z
  rw [pullCup_left,←G.regular_apply,←G.regular_one,G.regular_left,G.regular_left,
    inv_inv,mul_one,←pow_mul] at h
  exact h

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem exponent_eq {q i : ℕ}
    (h : ∀ z : Kˣ, (z : K)^(2*i) = (z : K)^(2*q)) : i = q := by
  have he : (↑(2*i : ℕ) : ℤ) - ↑(2*q : ℕ) = 0 := by
    apply powers_separate (K := K)
    intro z
    have hz : z^(2*i) = z^(2*q) :=
      Units.ext (by rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,h])
    rw [zpow_sub,zpow_natCast,zpow_natCast,hz,mul_inv_cancel]
  omega

theorem pullCup_eta_iff (sc : c.Scales d) (inj : Function.Injective (c.pullCup s))
    (q : ℕ) (x : G.H) : d.EtaDegree q (c.pullCup s x) ↔ x ∈ G.Hq q := by
  refine ⟨?_,c.pullCup_eta s sc⟩
  intro h
  let P := Bar.component K G.Aug
  obtain ⟨N,hN⟩ := Bar.sum_components x
  have hx : ∑ i ∈ Finset.range N, P i x = x := hN
  have he (z : Kˣ) :
      ∑ i ∈ Finset.range N, (z : K)^(2*i) • P i x = (z : K)^(2*q) • x := by
    apply inj
    apply G.separating_of_smooth s
    intro g
    rw [map_sum,map_sum,map_smul,map_smul,smul_eq_mul,← h g z]
    conv_rhs => rw [← hx,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,smul_eq_mul]
    exact (c.pullCup_eta s sc (Bar.component_mem K G.Aug x i) g z).symm
  rw [←hx]
  apply Submodule.sum_mem
  intro i hi
  by_cases hn : P i x = 0
  · rw [hn]
    exact Submodule.zero_mem _
  have hei : i = q := by
    apply exponent_eq (K := K)
    intro z
    have hz := congrArg (P i) (he z)
    rw [map_sum,Finset.sum_eq_single_of_mem i hi,map_smul,
        show P i (P i x) = P i x from Bar.component_same (Bar.component_mem K G.Aug x i),
        map_smul] at hz
    · exact (smul_left_inj hn).mp hz
    intro j _ hj
    rw [map_smul,show P i (P j x) = 0 from
      Bar.component_other (Bar.component_mem K G.Aug x j) hj.symm,smul_zero]
  subst i
  exact Bar.component_mem K G.Aug x q

end Arc
end
end CharTwo.AffineGroup
