import CharTwo.SymbolTorusVelocity

/-!
# A dense subset from velocities in every tangent direction

Independence of Laurent characters makes polynomial evaluation on
the Lie algebra faithful over an infinite ground field. Thus a
function vanishing along curves in every direction has zero initial
form at every order. Krull intersection proves the density test.
-/
namespace CharTwo
open Symbol MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type} [Field K] [Infinite K]

theorem Lattice.polynomial_zero {r : ℕ} {p : MvPolynomial (Fin r) K}
    (h : ∀ x : Fin r → K, aeval x p = 0) : p = 0 := by
  classical
  let encode (m : Fin r →₀ ℕ) : Lattice r := fun i => m i
  let decode (a : Lattice r) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (a i).toNat)
  have hl : Function.LeftInverse decode encode := by
    intro m
    apply Finsupp.equivFunOnFinite.injective
    rw [show decode _ = _ from rfl,Finsupp.equivFunOnFinite.apply_symm_apply]
    funext i
    exact Int.toNat_natCast _
  let s := p.support.image encode
  let c (a : Lattice r) := p.coeff (decode a)
  have hc (t : TorusPoints K r) : ∑ a ∈ s, (Lattice.character a t : K) • c a = 0 := by
    have he := congrArg (aeval (fun i => (t i : K))) p.as_sum
    rw [h,map_sum] at he
    rw [Finset.sum_image hl.injective.injOn,he]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Algebra.algebraMap_self_apply,
      smul_eq_mul,mul_comm]
    simp only [c,hl _,Lattice.character,encode,zpow_natCast,Units.coe_prod,Units.val_pow_eq_pow_val]
  apply MvPolynomial.ext
  intro m
  change p.coeff m = 0
  by_cases hm : m ∈ p.support
  · have ht := Lattice.coefficient_zero s c hc _ (Finset.mem_image_of_mem encode hm)
    simpa only [c,hl _] using ht
  · exact not_not.mp (mt MvPolynomial.mem_support_iff.mpr hm)

namespace AffineGroup
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [CharP K 2] [Algebra.FiniteType K A]

theorem polynomial_zero_on_lie {p : G.Q} (h : ∀ v : G.lie, G.model.atVector v p = 0) :
    p = 0 := by
  apply Lattice.polynomial_zero
  intro x
  obtain ⟨v,rfl⟩ := G.lieBasis.equivFun.surjective x
  exact h v

/-- A pointwise family meeting every tangent direction at the identity. -/
def AllDirections (G : AffineGroup K A) (S : Set (G.Point K)) : Prop :=
  ∀ v : G.lie, ∃ f : K → G.Point K, HasVelocity f v ∧ ∀ t, f t ∈ S

variable {S : Set (G.Point K)} (h : G.AllDirections S) {z : A}
include h

theorem AllDirections.order (hz : ∀ g ∈ S, g.eval z = 0) (n : ℕ) : z ∈ G.m ^ n := by
  induction n with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := HasVelocity.symbol ih
    have h0 : p = 0 := by
      apply polynomial_zero_on_lie (G := G)
      intro v
      obtain ⟨f,hf,hs⟩ := h v
      exact (he f v hf).vanish (fun t => hz _ (hs t))
    rw [h0,map_zero] at hp
    exact (term_eq_zero_iff (adic G.m) ih).mp hp.symm

theorem AllDirections.dense [IsDomain A] (hz : ∀ g ∈ S, g.eval z = 0) : z = 0 := by
  let := Algebra.FiniteType.isNoetherianRing K A
  have hn : G.m ≠ ⊤ := fun he => one_ne_zero
    ((G.ε.map_one).symm.trans ((G.mem_m _).mp (G.m.eq_top_iff_one.mp he)))
  exact CharTwo.adic_separated G.m hn (h.order hz)

end AffineGroup
end
end CharTwo
