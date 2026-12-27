import PhaseTwo.ManuscriptSpringerChart

/-!
# The positive root subgroups generate the contraction subgroup
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [Infinite K] [Fintype ι]

namespace Frame
variable (e : Frame F η ι) (S : Subgroup (G.Point K)) (h : ∀ i t, (e.q i).u t ∈ S)
include h

theorem realize_sum (hn : 0 < n) (s : Finset ι) (hs : ∀ i ∈ s, e.degree i = n) (t : ι → K) :
    ∃ z ∈ S, Profile η n z (∑ i ∈ s, t i • e.vec i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨1,S.one_mem,Profile.one _ _ hn⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,hp⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have he := hs i (Finset.mem_insert_self _ _)
    have hx := root_profile (e.q i) (e.degree_eq i) (e.positive i) (t i)
    rw [he] at hx
    rw [Finset.sum_insert hi]
    exact ⟨_,S.mul_mem (h i _) hy,hx.mul hp hn⟩

theorem generate : F.T.rising η ≤ S := by
  intro x hx
  obtain ⟨n,hn,hb⟩ := e.eventually
  have ht : ∃ z ∈ S, OrderAt η n (z*x) := by
    clear hb
    change 1 ≤ n at hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨1,S.one_mem,?_⟩
      rw [one_mul]
      exact ⟨hx,fun _ _ hi hj => (Nat.not_lt_of_ge hi hj).elim⟩
    | succ k hk ih =>
      obtain ⟨z,hz,ho⟩ := ih
      obtain ⟨v,hv,he⟩ := ho.leading hk
      have hw : Eigen η k (-v) := fun t => by rw [map_neg,he,smul_neg]
      obtain ⟨w,hw',hp⟩ := e.realize_sum S h hk (e.layer k)
        (fun i hi => (Finset.mem_filter.mp hi).2) (fun i => (-v).val.lin (e.b i))
      have hq : Profile η k w (-v) := (e.spans k hk (-v) hw) ▸ hp
      refine ⟨_,S.mul_mem hw' hz,?_⟩
      rw [mul_assoc]
      have hf := hq.mul hv hk
      rw [neg_add_cancel] at hf
      exact hf.step hk
  obtain ⟨z,hz,ht⟩ := ht
  have he := eq_inv_of_mul_eq_one_right (e.enough hn hb ht)
  rw [he]
  exact S.inv_mem hz

end Frame

end
end PhaseTwo.ManuscriptSpringer
