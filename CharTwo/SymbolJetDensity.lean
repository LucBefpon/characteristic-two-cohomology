import CharTwo.SymbolJetVelocity

/-!
# Density tested by finite jets

If every subgroup velocity extends to arbitrarily long jets inside
the zero set of a function, then the function vanishes on the entire
connected subgroup. In particular, an inclusion of closed connected
subgroups with identical tangent spaces is equality.
-/
namespace CharTwo.AffineGroup
open Symbol Symbol.Jets
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {B C : Subgroup (G.Point K)} {x y : A}

theorem InSubgroup.equal {R : Type} [CommRing R] [Algebra K R] {p : G.Point R}
    (hp : InSubgroup B p) (he : ∀ b ∈ B, b.eval x = b.eval y) : p.eval x = p.eval y := by
  have ht := hp (x-y) fun b hb => by rw [map_sub,he b hb,sub_self]
  rwa [map_sub,sub_eq_zero] at ht

variable [CharP K 2] [Algebra.FiniteType K A]

theorem direction_eval (s : G.Smooth) (v : G.lie) :
    ((JetVelocity.direction v).evaluate s).comp G.fromPolynomial = G.model.atVector v := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,coordLift_term,Direction.evaluate_linear,Restricted.atVector_X]
  exact G.coordLift_apply v i

theorem JetVelocity.test (s : G.Smooth) {n : ℕ} {v : G.lie}
    {p : G.Point (Trunc K (n+2))} (h : JetVelocity p v) (hx : x ∈ G.m ^ n)
    {q : G.Q} (hq : G.fromPolynomial q = term (adic G.m) n x hx) (hz : p.eval x = 0) :
    G.model.atVector v q = 0 := by
  let D := JetVelocity.direction v
  rw [← direction_eval s,AlgHom.comp_apply,hq]
  change D.evaluateRing s (term (adic G.m) n x hx) = 0
  rw [D.evaluateRing_term]
  have hh := (D.value_leading n x hx le_rfl p.eval h.isJet 0
    (hz.trans (map_zero _).symm)).2
  exact hh.symm.trans (Polynomial.coeff_zero _)

def JetVanishing (B : Subgroup (G.Point K)) (x : A) : Prop :=
  ∀ v ∈ subgroupLie B, ∀ n : ℕ, 2 ≤ n →
    ∃ p : G.Point (Trunc K n), InSubgroup B p ∧ JetVelocity p v ∧ p.eval x = 0

namespace JetVanishing
variable [Infinite K] (s : G.Smooth) (h : JetVanishing B x)
include s h

theorem order (n : ℕ) : ∃ y ∈ G.m ^ n, ∀ g ∈ B, g.eval y = g.eval x := by
  induction n with
  | zero => exact ⟨x,by rw [pow_zero,Ideal.one_eq_top];trivial,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := ih
    obtain ⟨y,hy,he',q,hq,hv,_⟩ := relative_symbol B hz
    have ht (g) (hg : g ∈ B) : g.eval y = g.eval x := (he' g hg).trans (he g hg)
    have h₀ : q = 0 := by
      apply polynomial_zero_on_lie (G := G)
      intro v
      rw [← hv]
      obtain ⟨p,hp,hp',hp₀⟩ := h _ (tangentProjection_mem B v) (n+2) (by omega)
      exact hp'.test s hy hq ((hp.equal ht).trans hp₀)
    rw [h₀,map_zero] at hq
    exact ⟨y,(term_eq_zero_iff (adic G.m) hy).mp hq.symm,ht⟩

theorem dense (hc : G.Connected (B : Set (G.Point K))) : ∀ g ∈ B, g.eval x = 0 := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let I := vanishIdeal (B : Set (G.Point K))
  let q := Ideal.Quotient.mk I
  let m := G.m.map q
  have hm : ∀ n : ℕ, q x ∈ m ^ n := by
    intro n
    obtain ⟨y,hy,he⟩ := h.order s n
    rw [show m = _ from rfl,← Ideal.map_pow]
    apply (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mpr
    exact ⟨y,hy,Ideal.Quotient.eq.mpr fun g hg => by rw [map_sub,he _ hg,sub_self]⟩
  have ht : m ≠ ⊤ := by
    intro he
    obtain ⟨y,hy,hy'⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
      (m.eq_top_iff_one.mp he)
    have h1 : y - 1 ∈ I := Ideal.Quotient.eq.mp (hy'.trans (map_one q).symm)
    have h2 : 1 ∈ G.m := by
      simpa only [sub_sub_cancel] using G.m.sub_mem hy (vanishIdeal_le B h1)
    exact one_ne_zero ((map_one G.ε).symm.trans ((G.mem_m _).mp h2))
  let _ : I.IsPrime := hc.prime
  exact Ideal.Quotient.eq_zero_iff_mem.mp (CharTwo.adic_separated m ht hm)

end JetVanishing

theorem Connected.le_of_tangent [IsAlgClosed K] (hc : G.Connected (B : Set (G.Point K)))
    (s : G.Smooth) (hC : G.Closed (C : Set (G.Point K))) (hle : C ≤ B)
    (ht : subgroupLie B ≤ subgroupLie C) (hc' : G.Connected (C : Set (G.Point K))) : B ≤ C := by
  intro g hg
  apply hC.test
  intro z hz
  apply JetVanishing.dense s _ hc g hg
  intro v hv n hn
  obtain ⟨p,hp,he⟩ := hc'.jet (ht hv) n hn
  exact ⟨p,fun a ha => hp a (fun b hb => ha b (hle hb)),he,hp z hz⟩

end
end CharTwo.AffineGroup
