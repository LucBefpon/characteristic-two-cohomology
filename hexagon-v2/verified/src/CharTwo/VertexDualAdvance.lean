import CharTwo.VertexDualConnect

/-!
# Compatibility between parameter powers

Increasing all powers by one multiplies the residue representative
by the product of the parameters. This fixes the comparison maps at
every finite stage and makes them compatible with the actual inclusions
of annihilated subcomplexes.
-/

noncomputable section
namespace CharTwo.Vertex.Duality

open Canonical Free Regular
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {S : Finset σ} {m n : ℕ} {i : σ} {j : ℤ} {x : R}
    [Fintype σ] {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    (P : Presentation K (Degree U) d w r g) (G : Grading (algebraMap K R) (Degree U))

include P G in
theorem prod_degree (S : Finset σ) : ∏ i ∈ S, r i ∈ U.space ((d : ℤ)*S.card) := by
  have h := G.prod (q := fun _ => (d : ℤ)) (u := r) S P.parameter
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm] at h
  exact h

include P G in
theorem advance_degree (hc : S.card = n) (hx : x ∈ U.space (j+shift d m n)) :
    (∏ i ∈ S, r i)*x ∈ U.space (j+shift d (m+1) n) := by
  have h := U.mul (prod_degree P G S) hx
  rwa [hc,show (d : ℤ)*n+(j+shift d m n) = j+shift d (m+1) n by rw [shift_next];omega] at h

variable [CharP K 2] [DecidableEq σ]

namespace Model

variable (M : Model U r S d n)

include G in
theorem connect_advance (hi : i ∉ S) (hx : x ∈ U.space (j+shift d m (n+1))) :
    M.connect P i m x - M.connect P i (m+1) ((∏ a ∈ insert i S, r a)*x) ∈
      boundary U r (insert i S) (m+1) (n+1) j := by
  have ht := advance_degree P G (S := insert i S) (by rw [Finset.card_insert_of_notMem hi,M.card]) hx
  have hs := stage_mono (Nat.le_succ m) (M.preimage_mem P G hi hx)
  rw [M.connect_apply,M.connect_apply]
  apply Duality.compare P G hi hs (M.preimage_mem P G hi ht)
  rw [M.smul_preimage,pow_succ',mul_smul,M.smul_preimage,Finset.prod_insert hi,mul_assoc]
  have hx' := adjusted hx
  have h₁ := boundary_smul (P.parameter i) (M.advance hx') rfl
  have h₂ := M.multiply (advance_degree P G M.card hx') (P.parameter i)
  have h := (boundary U r S (m+1) n ((d : ℤ)+(amount d m+j))).add_mem h₁ h₂
  rw [smul_sub,sub_add_sub_cancel] at h
  have e : amount d (m+1)+j = d + (amount d m+j) := by
    simp only [amount,Nat.cast_succ,add_mul,one_mul]
    omega
  rwa [e]

def insertOne (M : Model U r S d n) (P : Presentation K (Degree U) d w r g)
    (G : Grading (algebraMap K R) (Degree U)) (hi : i ∉ S) :
    Model U r (insert i S) d (n+1) where
  card := by rw [Finset.card_insert_of_notMem hi,M.card]
  rep := M.connect P i
  above := above_insert P G hi M.above
  cycle := M.connect_cycle P G hi
  onto := M.connect_onto P G hi
  kernel := M.connect_kernel P G hi
  multiply := M.connect_multiply P G hi
  advance := M.connect_advance P G hi

end Model

omit [DecidableEq σ] in
include P G in
theorem model_exists (S : Finset σ) : Nonempty (Model U r S d S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨empty U r d⟩
  | insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    exact ⟨ih.some.insertOne P G hi⟩

def fullModel (P : Presentation K (Degree U) d w r g)
    (G : Grading (algebraMap K R) (Degree U)) : Model U r Finset.univ d (Fintype.card σ) :=
  (model_exists P G Finset.univ).some

end CharTwo.Vertex.Duality
