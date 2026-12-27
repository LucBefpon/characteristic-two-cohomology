import PhaseTwo.ManuscriptSteinbergSelfExponent
import PhaseTwo.ManuscriptSteinbergUnipotent

/-! # The connected set of p-power elements in a centralizer -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Centralizer

open Algebra.TensorProduct
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A} {r p : ℕ}
    (T : G.Torus r) [Fact p.Prime] [CharP K p]

theorem torus_no_power {x : G.Point K} (hx : x ∈ T.τ.range) (h : Power p x) : x = 1 := by
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨n,hn⟩ := h
  rw [← map_pow,← T.τ.map_one] at hn
  rw [Flags.torus_order p t (n := n) (T.injective hn),map_one]

theorem pow_eval (k : ℕ) (a : A) :
    ∃ b : A, ∀ t ∈ T.τ.range, (t^(p^k : ℕ)).eval b = (t.eval a)^(p^k : ℕ) := by
  obtain ⟨S,c,hc⟩ := T.regular a
  choose z hz using T.character_regular
  refine ⟨∑ i ∈ S, c i ^ (p^k : ℕ) • z i,?_⟩
  rintro _ ⟨u,rfl⟩
  have he (i : Lattice r) (n : ℕ) : character i (u^n) = character i u ^ n := by
    induction n with
    | zero => rw [pow_zero,character_one,pow_zero]
    | succ n ih => rw [pow_succ,character_mul,ih,pow_succ]
  rw [hc,← iterateFrobenius_def,← map_pow]
  simp only [map_sum,map_mul,map_smul,smul_eq_mul,hz,he,Units.val_pow_eq_pow_val,
    iterateFrobenius_def]

theorem part_eval (k : ℕ) (a : A) :
    ∃ b : A, ∀ x : G.Point K, ∀ t ∈ T.τ.range, t^(p^k : ℕ) = x^(p^k : ℕ) →
      x.eval b = ((t⁻¹*x).eval a)^(p^k : ℕ) := by
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset (G.Δ a)
  choose c hc using pow_eval (p := p) T k
  refine ⟨∑ i ∈ S, (G.generic^(p^k : ℕ)).eval (c (G.σ i.1)) * i.2^(p^k : ℕ),
    fun x t ht he => ?_⟩
  rw [Point.mul_eval,hS,map_sum,← iterateFrobenius_def,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow,← Point.extend_eval,map_pow,extend_generic,← he,hc _ _ ht,
    ← Point.inv_eval,productMap_apply_tmul,iterateFrobenius_def,mul_pow]

variable {B : Subgroup (G.Point K)}
    (hz : B ≤ Subgroup.centralizer (T.τ.range : Set (G.Point K))) (ht : T.τ.range ≤ B)
    {k : ℕ} (hp : ∀ b ∈ B, b^(p^k : ℕ) ∈ T.τ.range)

include hz ht hp

omit [CharP K p] in
theorem parts [IsAlgClosed K] (x : G.Point K) (hx : x ∈ B) :
    ∃ t ∈ T.τ.range, t^(p^k : ℕ) = x^(p^k : ℕ) ∧ t⁻¹*x ∈ {x | x ∈ B ∧ Power p x} := by
  obtain ⟨t,ht',he⟩ := T.roots (p^k) (by have := (Fact.out : p.Prime).pos; positivity) (hp x hx)
  have h : Commute t⁻¹ x := Subgroup.mem_centralizer_iff.mp (hz hx) _ (T.τ.range.inv_mem ht')
  exact ⟨t,ht',he,B.mul_mem (B.inv_mem (ht ht')) hx,k,
    by rw [h.mul_pow,inv_pow,he,inv_mul_cancel]⟩

theorem parts_connected [IsAlgClosed K] [Algebra.FiniteType K A]
    (hc : G.Connected (B : Set (G.Point K))) : G.Connected ({x | x ∈ B ∧ Power p x}) := by
  let := Algebra.FiniteType.isNoetherianRing K A
  choose c he using part_eval (p := p) T k
  have van (a : A) (ha : c a ∈ vanishIdeal (B : Set (G.Point K))) :
      ∀ x ∈ {x | x ∈ B ∧ Power p x}, x.eval a = 0 := by
    rintro x ⟨hx,m,hm⟩
    have hv : x^(p^k : ℕ) = 1 := torus_no_power (p := p) T (hp _ hx)
      ⟨m,by rw [← pow_mul,Nat.mul_comm,pow_mul,hm,one_pow]⟩
    have hh := he a x 1 T.τ.range.one_mem (by rw [one_pow,hv])
    rw [ha x hx,inv_one,one_mul] at hh
    exact eq_zero_of_pow_eq_zero hh.symm
  apply Hull.connected_test {x | x ∈ B ∧ Power p x} ⟨1,B.one_mem,Power.one p⟩
  intro a b h
  have hm : c a * c b ∈ vanishIdeal (B : Set (G.Point K)) := by
    intro x hx
    obtain ⟨t,ht',he',hu⟩ := parts T hz ht hp x hx
    rw [map_mul,he a x t ht' he',he b x t ht' he',← mul_pow,h _ hu,zero_pow (by have := (Fact.out : p.Prime).pos; positivity)]
  exact (hc.prime.mem_or_mem hm).imp (van a) (van b)

end Centralizer

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
