import CharTwo.SymbolJetCoefficients

/-!
# Compatible coefficient systems on a subgroup

The constant term is evaluation at the identity. Each higher
coefficient is linear over the ground field. Multiplication is the
usual convolution on the antidiagonal of the requested order.
-/
namespace CharTwo.AffineGroup
open Symbol.Jets
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

structure SubgroupJet (B : Subgroup (G.Point K)) (n : ℕ) (q : ℕ → A →ₗ[K] K) : Prop where
  zero : ∀ a, q 0 a = G.ε a
  one : ∀ i, i < n → q i 1 = if i = 0 then 1 else 0
  mul : ∀ i, i < n → ∀ a b, q i (a*b) =
    ∑ u ∈ Finset.antidiagonal i, q u.1 a * q u.2 b
  vanishes : ∀ i, i < n → ∀ a ∈ vanishIdeal (B : Set (G.Point K)), q i a = 0

namespace SubgroupJet
variable {B : Subgroup (G.Point K)} {n : ℕ} {q : ℕ → A →ₗ[K] K}
  (h : SubgroupJet B n q) (L : Type) [Field L] [Algebra K L]

def atField (h : SubgroupJet B n q) (L : Type) [Field L] [Algebra K L] :
    G.Point (Trunc L n) := by
  let f : A → Trunc L n := fun a => write K n (fun i => algebraMap K L (q i a))
  have he (i : ℕ) (hi : i < n) (a : A) : read K L n i (f a) = algebraMap K L (q i a) :=
    read_write hi _
  have h1 : f 1 = 1 := by
    apply read_ext (K := K)
    intro i hi
    rw [he i hi,h.one i hi,read_one hi]
    split <;> simp
  have hs (c : K) (a : A) : f (c • a) = c • f a := by
    apply read_ext (K := K)
    intro i hi
    rw [he i hi,map_smul,map_smul (read K L n i),he i hi,smul_eq_mul,map_mul,Algebra.smul_def]
  refine ⟨{ toFun := f
            map_zero' := ?_
            map_one' := h1
            map_add' := ?_
            map_mul' := ?_
            commutes' := ?_ }⟩
  · intro a b
    apply read_ext (K := K)
    intro i hi
    rw [he i hi,h.mul i hi,map_sum,read_mul hi]
    refine Finset.sum_congr rfl fun u hu => ?_
    have := Finset.mem_antidiagonal.mp hu
    rw [map_mul,he u.1 (by omega),he u.2 (by omega)]
  · apply read_ext (K := K)
    intro i hi
    rw [he i hi,map_zero,map_zero,map_zero]
  · intro a b
    apply read_ext (K := K)
    intro i hi
    rw [he i hi,map_add,map_add,map_add,he i hi,he i hi]
  · intro c
    rw [Algebra.algebraMap_eq_smul_one,hs,h1,Algebra.algebraMap_eq_smul_one]

theorem read_atField (i : ℕ) (hi : i < n) (a : A) :
    read K L n i ((h.atField L).eval a) = algebraMap K L (q i a) :=
  read_write hi _

theorem atField_in : InSubgroup B (h.atField L) := by
  intro a ha
  apply read_ext (K := K)
  intro i hi
  rw [h.read_atField L i hi,h.vanishes i hi a ha,map_zero,map_zero]

theorem atField_center (hn : 0 < n) :
    Point.extend (origin K L hn) (h.atField L) = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [Point.extend_eval,← read_origin hn,h.read_atField L 0 hn,h.zero,Point.one_eval]

def firstSystem (v : G.lie) (i : ℕ) : A →ₗ[K] K :=
  if i = 0 then G.ε.toLinearMap else v.val.lin

theorem first {v : G.lie} (hv : v ∈ subgroupLie B) : SubgroupJet B 2 (firstSystem v) := by
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · intro i _
    by_cases hi : i = 0
    · rw [firstSystem,ite_eq_left hi,ite_eq_left hi,AlgHom.toLinearMap_apply,map_one]
    rw [firstSystem,ite_eq_right hi,ite_eq_right hi]
    exact ((mem_lie _).mp v.property).one
  · intro i hi a b
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
      exact map_mul G.ε a b
    · rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
      change v.val.lin (a*b) = G.ε a * v.val.lin b + v.val.lin a * G.ε b
      rw [v.property,mul_comm _ (G.ε b)]
  · intro i _ a ha
    rw [firstSystem]
    split
    · exact (G.mem_m _).mp (vanishIdeal_le B ha)
    · exact hv _ ha

end SubgroupJet
end
end CharTwo.AffineGroup
