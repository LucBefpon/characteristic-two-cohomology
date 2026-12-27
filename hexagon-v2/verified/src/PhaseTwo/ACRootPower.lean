import PhaseTwo.ACRankOne

/-!
# Odd powers along simple root groups

The first derivative of an odd power recovers the parameter after normalization.
This extends the rank-one formula across the complement of the big cell, with
both sides given by regular functions of the base point.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

omit [IsAlgClosed K] [CharP K 2] in
theorem first_mul (p q : K[X]) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j),Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add]

omit [IsAlgClosed K] in
theorem first_odd (p : K[X]) (r : ℕ) :
    (p^(2*r+1)).coeff 1 = p.coeff 0 ^ (2*r) * p.coeff 1 := by
  have he : (p^(2*r)).coeff 1 = 0 := by
    rw [Nat.mul_comm,pow_mul,pow_two,first_mul,mul_comm _ ((p^r).coeff 0),
      CharTwo.add_self_eq_zero]
  rw [pow_succ,first_mul,he,zero_mul,add_zero,coeff_zero_eq_eval_zero,eval_pow,
    coeff_zero_eq_eval_zero]

omit [IsAlgClosed K] in
theorem first_scaled (c b : K) (r : ℕ) :
    (C b * (1+C c*X)^(2*r+1)).coeff 1 = b*c := by
  rw [coeff_C_mul,first_odd,coeff_zero_eq_eval_zero,eval_add,eval_one,eval_mul,
    eval_X,mul_zero,add_zero,one_pow,one_mul,coeff_add,coeff_mul_X,coeff_C_zero,
    coeff_one,ite_eq_right (by decide),zero_add]

/-- Polynomial identity used for right multiplication by a simple root group. -/
def RootPower (f : A) (r : ℕ) (p : F.Parameter a) : Prop :=
  ∃ q : A, ∀ (g : G.Point K) (s : K),
    (g*p.u s).eval f * g.eval f ^ (2*r) = (g.eval f + g.eval q*s) ^ (2*r+1)

omit [IsAlgClosed K] [Algebra.FiniteType K A] [CharP K 2] in
theorem rootPower_constant {f : A} (r : ℕ) (p : F.Parameter a)
    (h : ∀ s, G.regularR (p.u s) f = f) : RootPower f r p := by
  refine ⟨0,fun g s => ?_⟩
  rw [map_zero,zero_mul,add_zero,pow_succ',← G.regular_apply f (g*_),
    ← G.regular_right,h]
  rfl

omit [IsAlgClosed K] [Algebra.FiniteType K A] [CharP K 2] in
theorem minor_lower_power {f : A} (hf : F.Minor lam f) (r : ℕ) (p : d.Root a) :
    RootPower f r p.minus :=
  rootPower_constant r p.minus fun s => hf.lower _ (p.negative s)

theorem minor_upper_power (red : G.Reductive) (hd : d.Dominant lam) {f : A}
    (hf : F.Minor lam f) (p : d.RootGroups) (ha : a ∈ d.roots)
    (hs : a ∈ simpleRoots d.roots)
    {r : ℕ} (hm : Lattice.pair lam (d.coroot a) = 0 ∨
      Lattice.pair lam (d.coroot a) = (↑(2*r+1 : ℕ) : ℤ)) :
    RootPower f r (p.root a ha).plus := by
  let := red.domain
  obtain ⟨rank,hnd⟩ := root_structure K G red F d
  let P := (p.root a ha).plus
  have hcell (u : G.Point K) (hu : u ∈ F.U) (t : TorusPoints K F.rank)
      (v : G.Point K) (hv : v ∈ F.Uminus) :
      ∃ c : K, ∀ s : K, (u*F.T.τ t*v*P.u s).eval f =
        (u*F.T.τ t*v).eval f * (1+c*s)^(2*r+1) := by
    have haux : ∃ c : K, ∀ s : K, (v*P.u s).eval f = (1+c*s)^(2*r+1) := by
      rcases hm with h0|h
      · obtain ⟨c,he⟩ := minor_simple_cell red hd hf p ha hs (m := 0) h0 hv
        exact ⟨0,fun s => by rw [he,pow_zero,zero_mul,add_zero,one_pow]⟩
      exact minor_simple_cell red hd hf p ha hs h hv
    obtain ⟨c,he⟩ := haux
    refine ⟨c,fun s => ?_⟩
    rw [mul_assoc _ v, mul_assoc, minor_upper hf hu, minor_torus_left red hd hf,
      he, hf.at_product hu t hv]
  let q := field G P.vector f
  have he (s : K) : G.regularR (P.u s) f * f^(2*r) =
      (f + q * algebraMap K A s) ^ (2*r+1) := by
    apply sub_eq_zero.mp
    apply (rank.spaces hnd).dense_product rank.central
    rintro u hu _ ⟨t,rfl⟩ v hv
    let g := u*F.T.τ t*v
    obtain ⟨c,hc⟩ := hcell u hu t v hv
    have hdv : g.eval q = g.eval f * c := by
      have hp : P.path.eval (G.regularL g⁻¹ f) = C (g.eval f) * (1+C c*X)^(2*r+1) := by
        apply Polynomial.funext
        intro z
        rw [← Point.specializeAt_eval,P.path_at,← G.regular_apply,G.regular_left,inv_inv,
          eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_mul,eval_C,eval_X]
        exact hc z
      rw [← G.regular_apply,parameter_value (G.separating_of_smooth red.smooth),hp,first_scaled]
    rw [map_sub, map_mul,map_pow,map_pow,map_add,map_mul,AlgHom.commutes,
      Algebra.algebraMap_self_apply,← G.regular_apply (G.regularR _ _),G.regular_right,
      G.regular_apply,hc,hdv]
    apply sub_eq_zero.mpr
    change g.eval f * (1+c*s)^(2*r+1) * g.eval f^(2*r) =
      (g.eval f + g.eval f * c * s)^(2*r+1)
    rw [show g.eval f + g.eval f * c * s = g.eval f * (1+c*s) by ring,mul_pow]
    ring
  refine ⟨q,fun g s => ?_⟩
  have h := congrArg g.eval (he s)
  rw [map_mul,map_pow,map_pow,map_add,map_mul,AlgHom.commutes,
    Algebra.algebraMap_self_apply,← G.regular_apply (G.regularR _ _),G.regular_right,
    G.regular_apply] at h
  exact h

end
end CharTwo.PhaseTwo.AC
