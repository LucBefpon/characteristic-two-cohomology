import CharTwo.SymbolSubgroupSmooth
import CharTwo.SymbolBorelTransport
import CharTwo.SymbolSmooth

/-!
# Arbitrarily long test-algebra jets of subgroup directions

Velocities add under multiplication, transform by the adjoint action
under conjugation, and extend to every prescribed finite length on a
connected subgroup.
-/
namespace CharTwo.AffineGroup
open Symbol Symbol.Jets Polynomial Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {n : ℕ} {p q : G.Point (Trunc K n)} {v w : G.lie}

structure JetVelocity (p : G.Point (Trunc K n)) (v : G.lie) : Prop where
  length : 2 ≤ n
  zero : ∀ a, read K K n 0 (p.eval a) = G.ε a
  one : ∀ a, read K K n 1 (p.eval a) = v.val.lin a

namespace JetVelocity
variable (h : JetVelocity p v)
include h

theorem center (hn : 0 < n) : Point.extend (origin K K hn) p = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [Point.extend_eval,← read_origin hn,h.zero,Point.one_eval,Algebra.algebraMap_self_apply]

theorem mul (k : JetVelocity q w) : JetVelocity (p*q) (v+w) := by
  have hn := h.length
  refine ⟨hn,fun a => ?_,fun a => ?_⟩
  · have ht : Point.extend (origin K K (by omega : 0 < n)) (p*q) = 1 := by
      rw [map_mul,h.center,k.center,one_mul]
    rw [read_origin (by omega : 0 < n),← Point.extend_eval,ht,Point.one_eval,
      Algebra.algebraMap_self_apply]
  have ht (t : A ⊗[K] A) : read K K n 1 (productMap p.eval q.eval t) =
      pair (1 : G.Dual).lin w.val.lin t + pair v.val.lin (1 : G.Dual).lin t := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => rw [map_add,map_add,ht,hs,map_add,map_add,add_add_add_comm]
    | tmul a b =>
      rw [productMap_apply_tmul,read_mul (by omega : 1 < n),Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero,Finset.sum_singleton,pair_tmul,pair_tmul]
      change read K K n 0 (p.eval a) * read K K n 1 (q.eval b) +
        read K K n 1 (p.eval a) * read K K n 0 (q.eval b) = _
      rw [h.zero,h.one,k.zero,k.one]
      rfl
  rw [Point.mul_eval,ht,← Dual.mul_apply,← Dual.mul_apply,one_mul,mul_one,add_comm]
  rfl

theorem transport (t : G.Point K) :
    JetVelocity (base _ t * p * (base _ t)⁻¹) (localAd t v) := by
  have he : base _ t * p * (base _ t)⁻¹ = (conjugate t⁻¹).point p := by
    rw [conjugate_point,base_inv,inv_inv]
  rw [he]
  refine ⟨h.length,fun a => ?_,fun a => ?_⟩
  · rw [Hom.point_eval,h.zero,Hom.counit]
  rw [Hom.point_eval,h.one]
  rfl

theorem inv [CharP K 2] : JetVelocity p⁻¹ v := by
  refine ⟨h.length,fun a => ?_,fun a => ?_⟩
  · rw [Point.inv_eval,h.zero,G.counit_inv]
  rw [Point.inv_eval,h.one]
  have he := ((mem_lie _).mp v.property).op_pow 1 (G.transfer_mem_sq a)
  rw [pow_one,G.mem_m,Dual.op_counit,transfer_apply,map_add] at he
  exact add_left_cancel (he.trans (twice K (v.val.lin a)).symm)

omit h in
def direction (v : G.lie) : Direction G K := ⟨v.val.lin,v.property⟩

theorem isJet : (direction v).IsJet p.eval := by
  intro a f hf
  have hn := h.length
  apply read_ext (K := K)
  intro i hi
  rw [read_cut hi,read_cut hi,← read_cut (K := K) (by omega : i < n) f,← hf]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [h.zero,Direction.first_zero,Algebra.algebraMap_self_apply]
  · rw [h.one,Direction.first_one];rfl

end JetVelocity

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {B : Subgroup (G.Point K)}

theorem Connected.jet_system (hc : G.Connected (B : Set (G.Point K))) (hv : v ∈ subgroupLie B)
    (n : ℕ) (hn : 2 ≤ n) : ∃ q, SubgroupJet B n q ∧ q 1 = v.val.lin := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_,SubgroupJet.first hv,rfl⟩
  | succ n hn ih =>
    obtain ⟨q,hq,he⟩ := ih
    obtain ⟨p,hp,hp'⟩ := hq.lift hc (by omega)
    exact ⟨p,hp,(hp' 1 (by omega)).trans he⟩

theorem Connected.jet (hc : G.Connected (B : Set (G.Point K))) (hv : v ∈ subgroupLie B)
    (n : ℕ) (hn : 2 ≤ n) : ∃ p : G.Point (Trunc K n), InSubgroup B p ∧ JetVelocity p v := by
  obtain ⟨q,hq,hq'⟩ := hc.jet_system hv n hn
  refine ⟨hq.atField K,hq.atField_in K,hn,fun a => ?_,fun a => ?_⟩
  · rw [hq.read_atField K 0 (by omega),hq.zero,Algebra.algebraMap_self_apply]
  rw [hq.read_atField K 1 (by omega),hq',Algebra.algebraMap_self_apply]

end
end CharTwo.AffineGroup
