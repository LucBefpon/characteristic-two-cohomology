import CharTwo.LocalTorusExponent
import CharTwo.LocalHullStabilizer

/-!
# Recovering the unipotent part in a torus centralizer

If a common qth power lands in the central torus, the qth powers of
all regular functions of the unipotent part are regular. This gives
connectedness without assuming a priori that the unipotent points
form a subgroup.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A} {r : ℕ}
    (T : G.Torus r)

theorem roots [IsAlgClosed K] (q : ℕ) (hq : 0 < q) {x : G.Point K} (hx : x ∈ T.τ.range) :
    ∃ t ∈ T.τ.range, t^q = x := by
  obtain ⟨u,rfl⟩ := hx
  choose z hz using fun i => unit_power q (by omega) (u i)
  refine ⟨T.τ z,⟨z,rfl⟩,?_⟩
  rw [← map_pow]
  exact congrArg T.τ (funext fun i => by rw [Pi.pow_apply,← zpow_natCast,hz])

variable [CharP K 2]

theorem pow_eval (k : ℕ) (a : A) :
    ∃ b : A, ∀ t ∈ T.τ.range, (t^(2^k : ℕ)).eval b = (t.eval a)^(2^k : ℕ) := by
  obtain ⟨S,c,hc⟩ := T.regular a
  choose z hz using T.character_regular
  refine ⟨∑ i ∈ S, c i ^ (2^k : ℕ) • z i,?_⟩
  rintro _ ⟨u,rfl⟩
  have he (i : Lattice r) (n : ℕ) : character i (u^n) = character i u ^ n := by
    induction n with
    | zero => rw [pow_zero,character_one,pow_zero]
    | succ n ih => rw [pow_succ,character_mul,ih,pow_succ]
  rw [hc,← iterateFrobenius_def,← map_pow]
  simp only [map_sum,map_mul,map_smul,smul_eq_mul,hz,he,Units.val_pow_eq_pow_val,
    iterateFrobenius_def]

theorem part_eval (k : ℕ) (a : A) :
    ∃ b : A, ∀ x : G.Point K, ∀ t ∈ T.τ.range, t^(2^k : ℕ) = x^(2^k : ℕ) →
      x.eval b = ((t⁻¹*x).eval a)^(2^k : ℕ) := by
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset (G.Δ a)
  choose c hc using T.pow_eval k
  refine ⟨∑ i ∈ S, (G.generic^(2^k : ℕ)).eval (c (G.σ i.1)) * i.2^(2^k : ℕ),
    fun x t ht he => ?_⟩
  rw [Point.mul_eval,hS,map_sum,← iterateFrobenius_def,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow,← Point.extend_eval,map_pow,extend_generic,← he,hc _ _ ht,
    ← Point.inv_eval,productMap_apply_tmul,iterateFrobenius_def,mul_pow]

variable {B : Subgroup (G.Point K)}
    (hz : B ≤ Subgroup.centralizer (T.τ.range : Set (G.Point K))) (ht : T.τ.range ≤ B)
    {k : ℕ} (hp : ∀ b ∈ B, b^(2^k : ℕ) ∈ T.τ.range)

include hz ht hp

omit [CharP K 2] in
theorem parts [IsAlgClosed K] (x : G.Point K) (hx : x ∈ B) :
    ∃ t ∈ T.τ.range, t^(2^k : ℕ) = x^(2^k : ℕ) ∧ t⁻¹*x ∈ unipotents B := by
  obtain ⟨t,ht',he⟩ := T.roots (2^k) (by positivity) (hp x hx)
  have h : Commute t⁻¹ x := Subgroup.mem_centralizer_iff.mp (hz hx) _ (T.τ.range.inv_mem ht')
  exact ⟨t,ht',he,B.mul_mem (B.inv_mem (ht ht')) hx,k,
    by rw [h.mul_pow,inv_pow,he,inv_mul_cancel]⟩

theorem parts_connected [IsAlgClosed K] [Algebra.FiniteType K A]
    (hc : G.Connected (B : Set (G.Point K))) : G.Connected (unipotents B) := by
  let := Algebra.FiniteType.isNoetherianRing K A
  choose c he using T.part_eval k
  have van (a : A) (ha : c a ∈ vanishIdeal (B : Set (G.Point K))) :
      ∀ x ∈ unipotents B, x.eval a = 0 := by
    rintro x ⟨hx,m,hm⟩
    have hv : x^(2^k : ℕ) = 1 := T.no_unipotent (hp _ hx)
      ⟨m,by rw [← pow_mul,Nat.mul_comm,pow_mul,hm,one_pow]⟩
    have hh := he a x 1 T.τ.range.one_mem (by rw [one_pow,hv])
    rw [ha x hx,inv_one,one_mul] at hh
    exact eq_zero_of_pow_eq_zero hh.symm
  apply Hull.connected_test _ ⟨1,unipotents_one _⟩
  intro a b h
  have hm : c a * c b ∈ vanishIdeal (B : Set (G.Point K)) := by
    intro x hx
    obtain ⟨t,ht',he',hu⟩ := T.parts hz ht hp x hx
    rw [map_mul,he a x t ht' he',he b x t ht' he',← mul_pow,h _ hu,zero_pow (by positivity)]
  exact (hc.prime.mem_or_mem hm).imp (van a) (van b)

end
end CharTwo.AffineGroup.Torus
