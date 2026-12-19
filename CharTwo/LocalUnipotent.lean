import CharTwo.SymbolFlag
import CharTwo.SymbolRootParameters
import CharTwo.Evaluation

/-!
# Cocharacter contraction implies unipotence

The difference operator of a contracted point strictly raises height.
In characteristic two the difference for its square raises twice as
far. Applying this to enough iterates in the regular representation
kills all differences on a finite algebra generating set.
-/

namespace CharTwo.AffineGroup.Flag
open Symbol
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    [Infinite K] {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
    {g : G.Point K} (h : F.Contracts d.twiceRho g)
include h

theorem Contracts.iterate (n : ℕ) {i : F.P} {a : A} (ha : a ∈ d.weights.eig G.regularL i)
    (j : F.P) (hj : d.height j ≤ d.height i + n) :
    d.regular_split.proj j (G.regularL (g^(2^n : ℕ)) a - a) = 0 := by
  induction n generalizing i a j with
  | zero =>
    rw [pow_zero,pow_one]
    exact h.strict d d.regular_split (regular_coefficients G) ha j (by simpa [Data.height] using hj)
  | succ n ih =>
    let r := g^(2^n : ℕ)
    let b := G.regularL r a - a
    have he : G.regularL (g^(2^(n+1) : ℕ)) a - a = G.regularL r b - b := by
      have hn (c : A) : -c = c := neg_eq_of_add_eq_zero_left (twice K c)
      rw [pow_succ,pow_mul,sq,map_mul,mul_apply_eq_comp]
      change G.regularL r (G.regularL r a) - a = _
      simp only [b,map_add,sub_eq_add_neg,hn]
      rw [add_assoc,← add_assoc (G.regularL r a),twice K,zero_add]
    rw [he,← d.regular_split.sum_proj b,map_sum,← Finset.sum_sub_distrib,map_sum]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : d.height k ≤ d.height i + n
    · rw [show d.regular_split.proj k b = 0 from ih ha k hk,map_zero,sub_zero,map_zero]
    exact ih (d.regular_split.weight_proj k b) j (by omega)

theorem Contracts.fixed (a : A) :
    ∃ N : ℕ, ∀ n ≥ N, G.regularL (g^(2^n : ℕ)) a = a := by
  let s := d.regular_split
  obtain ⟨m,hm⟩ := regularL_exhaust s a
  let q := (s.support a).sup (fun i => (-d.height i).toNat)
  refine ⟨(heightCut m).toNat + q,fun n hn => sub_eq_zero.mp (s.zero_of_proj ?_)⟩
  intro j
  by_cases hj : heightCut m < d.height j
  · rw [map_sub,(s.mem_level.mp hm) _ j hj,s.bound hm j hj,sub_self]
  rw [← s.sum_proj a,map_sum,← Finset.sum_sub_distrib,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hq : (-d.height i).toNat ≤ q := Finset.le_sup (f := fun i => (-d.height i).toNat) hi
  exact h.iterate d n (s.weight_proj i a) j (by omega)

theorem Contracts.unipotent [Algebra.FiniteType K A] :
    ∃ n : ℕ, g^(2^n : ℕ) = 1 := by
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  choose N hN using fun a => h.fixed d a
  let n := S.sup N
  let r := g^(2^n : ℕ)
  have hf : Arc.leftPull r = AlgHom.id K A := by
    apply AlgHom.ext
    intro a
    have ha : a ∈ Algebra.adjoin K (S : Set A) := by rw [hS]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact hN a n (Finset.le_sup ha)
    | algebraMap c => rw [AlgHom.commutes,AlgHom.commutes]
    | add _ _ _ _ hx hy => rw [map_add,hx,hy,map_add]
    | mul _ _ _ _ hx hy => rw [map_mul,hx,hy,map_mul]
  refine ⟨n,inv_eq_one.mp (show r⁻¹ = 1 from Point.ext (AlgHom.ext (fun a => ?_)))⟩
  have he := G.regular_left a r 1
  rw [G.regularL_apply,hf,AlgHom.id_apply,mul_one] at he
  exact he.symm

end
end CharTwo.AffineGroup.Flag
