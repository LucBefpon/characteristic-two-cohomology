import PhaseTwo.ManuscriptMinusculeWeights

/-!
# The first two coefficients exhaust a minuscule root string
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

open Polynomial Path.Scaled
variable {η : F.Y}

structure Direction (d : F.Data) (lam b : F.P) (η : F.Y) : Prop where
  self : pair b η = 2
  bound : ∀ ν ∈ weylOrbit d lam, pair ν η ≤ 1

variable (red : G.Reductive) (hm : IsMinuscule d lam)
    (hx : x ∈ d.inducedSpace lam) (hw : x ∈ d.weights.eig G.regularL μ)
    (q : F.Parameter b) (hb : Direction d lam b η)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Direction.ne (h : Direction d lam b η) : b ≠ 0 := by
  intro h0
  have := h.self
  rw [h0,zero_pair] at this
  omega

include red hm hx hw hb
omit hw in
theorem over (n : ℕ) (hn : 1 < pair μ η + 2 * (n : ℤ)) :
    Flag.Path.Scaled.component d.regular_split μ b q.path x n = 0 := by
  by_contra he
  have hc : Flag.Path.Scaled.component d.regular_split μ b q.path x n ∈ d.inducedSpace lam :=
    d.regular_split.proj_mem (fun t _ => d.inducedSpace_stable lam t)
      (d.inducedSpace_stable lam _ _ hx) _
  have hv : Flag.Path.Scaled.component d.regular_split μ b q.path x n ∈ d.weights.eig G.regularL (ray μ b n) :=
    d.regular_split.weight_proj _ _
  have ht := hb.bound _ (orbit red hm hc hv he)
  rw [ray,add_pair,smul_pair,hb.self] at ht
  omega

theorem short (hμ : -1 ≤ pair μ η) (z : K) :
    G.regularL (q.u z) x = x + z • Flag.Path.Scaled.component d.regular_split μ b q.path x 1 := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro e
  obtain ⟨P,hP,hc⟩ := Flag.Path.Scaled.coordinates d.regular_split (Flag.regular_coefficients G)
    q.scaled hb.ne hw e
  have hdeg : P.natDegree ≤ 1 := natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [← hc,over red hm hx q hb n (by omega),map_zero]
  have hp : P = C (P.coeff 1) * X + C (P.coeff 0) := by
    ext n
    rw [coeff_add,coeff_C_mul,coeff_X,coeff_C]
    by_cases hn : n = 1
    · subst n; simp
    by_cases hz : n = 0
    · subst n; simp
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n)]
    simp [hz,Ne.symm hn]
  have hz := congrArg (Polynomial.eval z) hp
  rw [hP,q.path_at,eval_add,eval_mul,eval_X,eval_C,eval_C,← hc,← hc,
    Flag.Path.Scaled.initial d.regular_split (Flag.regular_coefficients G) q.scaled hb.ne hw] at hz
  rw [map_sub,map_add,map_smul,smul_eq_mul,hz,mul_comm,add_comm,sub_self]

end
end PhaseTwo.ManuscriptMinuscule
