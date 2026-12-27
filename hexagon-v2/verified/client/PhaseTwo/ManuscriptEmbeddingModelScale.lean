import PhaseTwo.ManuscriptEmbeddingModelEquation

/-!
# Clearing denominators on a standard open of a homogeneous coordinate ring
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

open Polynomial

structure Standard (h : R →ₐ[K] Polynomial S) : Prop where
  injective : Function.Injective h
  clears : ∀ z : S, ∃ N : ℕ, ∀ m ≥ N, ∃ w : R,
    h w = Polynomial.C z * Polynomial.X ^ m

theorem scale {n k : ℕ} {c : ℕ → S} {a b : S}
    (he : a ^ n = ∑ i ∈ Finset.range n, c i * a^i * b^(n-i)) :
    (Polynomial.C a * Polynomial.X ^ (k+k)) ^ n =
      ∑ i ∈ Finset.range n, (Polynomial.C (c i) * Polynomial.X ^ (k*(n-i))) *
      (Polynomial.C a * Polynomial.X ^ (k+k))^i *
      (Polynomial.C b * Polynomial.X ^ k)^(n-i) := by
  rw [mul_pow,←map_pow,he,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.add_sub_of_le (Finset.mem_range.mp hi).le
  have ht : (k+k)*n = k*(n-i) + (k+k)*i + k*(n-i) := by
    conv_lhs => rw [←hi']
    ring
  rw [map_mul,map_mul,map_pow,map_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,ht,
    pow_add,pow_add]
  ring

theorem uniform {h : R →ₐ[K] Polynomial S} (s : Standard h) (a b : S)
    (c : ℕ → S) (n : ℕ) :
    ∃ (k : ℕ) (u v : R) (d : ℕ → R),
      h u = Polynomial.C a * Polynomial.X ^ (k+k) ∧
      h v = Polynomial.C b * Polynomial.X ^ k ∧
      ∀ i ∈ Finset.range n, h (d i) = Polynomial.C (c i) * Polynomial.X ^ (k*(n-i)) := by
  choose N hN using s.clears
  let k := N a + N b + (Finset.range n).sup fun i => N (c i)
  obtain ⟨u,hu⟩ := hN a (k+k) (by unfold k; omega)
  obtain ⟨v,hv⟩ := hN b k (by unfold k; omega)
  have ex (i : ℕ) : ∃ z : R, i ∈ Finset.range n →
      h z = Polynomial.C (c i) * Polynomial.X ^ (k*(n-i)) := by
    by_cases hi : i ∈ Finset.range n
    · have hm : N (c i) ≤ k := (Finset.le_sup (f := fun j => N (c j)) hi).trans
        (Nat.le_add_left _ _)
      obtain ⟨z,hz⟩ := hN (c i) (k*(n-i))
        (hm.trans (Nat.le_mul_of_pos_right k (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))))
      exact ⟨z, fun _ => hz⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose d hd using ex
  exact ⟨k,u,v,d,hu,hv,hd⟩

end
end PhaseTwo.ManuscriptEmbedding.Model
