import CharTwo.VertexParameterSequence
import CharTwo.VertexFree

/-!
# First syzygies and deletion of a homogeneous parameter

The penultimate Koszul group tests whether every linear relation is
given by a symmetric matrix with zero diagonal in characteristic two.
This condition descends to any subfamily by induction on degree.
-/

noncomputable section
namespace CharTwo.Vertex.Stage.Residue

open Regular
set_option autoImplicit false

variable {ι K R : Type} [Field K] [CommRing R] [Algebra K R] [DecidableEq ι]
    {r : ι → R} {T : Finset ι} {H : ℤ → R → Prop} {q d : ℤ}

/-- In characteristic two the matrices generating Koszul syzygies are
symmetric with zero diagonal. -/
def Solved (r : ι → R) (T : Finset ι) (c : ι → R) : Prop :=
  ∃ u : ι → ι → R, (∀ i, u i i = 0) ∧ (∀ i j, u i j = u j i) ∧
    ∀ i ∈ T, c i = ∑ j ∈ T, r j * u i j

def Relations (r : ι → R) (T : Finset ι) (H : ℤ → R → Prop) : Prop :=
  ∀ (q : ℤ) (c : ι → R), (∀ i, H q (c i)) → (∑ i ∈ T, r i * c i) = 0 → Solved r T c

theorem Sequence.relations [Fintype ι] [CharP R 2] {L : Ideal R}
    (h : Sequence r L ⊥ (Fintype.card ι)) (H : ℤ → R → Prop) : Relations r Finset.univ H := by
  intro q c _ hc
  cases isEmpty_or_nonempty ι with
  | inl h₀ => exact ⟨0,fun _ => rfl,fun _ _ => rfl,fun i => isEmptyElim i⟩
  | inr h₀ =>
    let S := (Finset.univ : Finset ι)
    let x (s : Finset ι) := ∑ i, if s = S.erase i then c i else 0
    have he (i) : x (S.erase i) = c i := by
      unfold x
      simp only [Finset.erase_inj S (Finset.mem_univ i),Finset.sum_ite_eq,Finset.mem_univ,
        ite_true]
    let p := Fintype.card ι - 1
    have hp : p+1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
    have hx : Cycle r ⊥ p x := by
      intro s hs
      rw [Finset.eq_univ_of_card _ (hs.trans hp),diff_apply,Ideal.mem_bot]
      exact (Finset.sum_congr rfl fun i _ => congrArg (r i * ·) (he i)).trans hc
    obtain ⟨y,hy⟩ := h.vanish (show p < Fintype.card ι by omega) hx
    let u (i j : ι) := if i = j then 0 else y ((S.erase i).erase j)
    refine ⟨u,fun i => ite_eq_left rfl,fun i j => ?_,fun i hi => ?_⟩
    · unfold u
      by_cases hij : i = j
      · subst j;rfl
      rw [ite_eq_right hij,ite_eq_right (Ne.symm hij),Finset.erase_right_comm]
    have hm := hy (S.erase i) (by rw [Finset.card_erase_of_mem hi,Finset.card_univ])
    rw [Pi.sub_apply,Ideal.mem_bot,sub_eq_zero,he,diff_apply] at hm
    rw [hm,← Finset.sum_erase (s := S) (a := i) (f := fun j => r j * u i j)
      (by rw [show u i i = 0 from ite_eq_left rfl,mul_zero])]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show u i j = _ from ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]

variable (G : Grading (algebraMap K R) H)

include G in
theorem Relations.delete {i : ι} (hi : i ∉ T) (hd : 0 < d) (hr : ∀ j, H d (r j))
    (h : Relations r (insert i T) H) : Relations r T H := by
  suffices aux : ∀ n : ℕ, ∀ q : ℤ, q < n → ∀ c : ι → R,
      (∀ j, H q (c j)) → (∑ j ∈ T, r j * c j) = 0 → Solved r T c from
    fun q => aux (q.toNat+1) q (by omega)
  intro n
  induction n with
  | zero =>
    intro q hq c hc _
    exact ⟨0,fun _ => rfl,fun _ _ => rfl,fun j _ => by
      rw [G.positive (by omega) (hc j)];simp⟩
  | succ n ih =>
    intro q hq c hc he
    let a (j) := if j = i then 0 else c j
    have hzero : a i = 0 := ite_eq_left rfl
    have hsame (j) (hj : j ∈ T) : a j = c j := ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))
    have ha (j) : H q (a j) := by
      unfold a
      split
      · exact (G.fixed_iff _ _).mp (map_zero _)
      exact hc _
    have hs : (∑ j ∈ insert i T, r j * a j) = 0 := by
      rw [Finset.sum_insert hi,hzero,mul_zero,zero_add]
      exact (Finset.sum_congr rfl fun j hj => congrArg (r j * ·) (hsame j hj)).trans he
    obtain ⟨u,hu,hcmm,hrep⟩ := h q a ha hs
    let v j k := G.proj (q-d) (u j k)
    have hv (j) (hj : j ∈ insert i T) : a j = r i*v j i + ∑ k ∈ T, r k * v j k := by
      have hm := congrArg (G.proj q) (hrep j hj)
      rw [G.fixed (ha j),map_sum] at hm
      rw [← Finset.sum_insert (f := fun k => r k * v j k) hi,hm]
      exact Finset.sum_congr rfl fun k _ => G.times (hr k) _ _
    have hsym (j k) : v j k = v k j := congrArg _ (hcmm j k)
    have hdiag (j) : v j j = 0 := by unfold v;rw [hu,map_zero]
    have hv0 := hv i (Finset.mem_insert_self _ _)
    rw [hzero,hdiag,mul_zero,zero_add] at hv0
    obtain ⟨w,hw,hws,hwr⟩ := ih (q-d) (by omega) (v i) (fun j => G.homogeneous _ _) hv0.symm
    refine ⟨fun j k => v j k + r i*w j k,fun j => ?_,fun j k => ?_,fun j hj => ?_⟩
    · dsimp only;rw [hdiag,hw,mul_zero,zero_add]
    · dsimp only;rw [hsym j k,hws j k]
    rw [← hsame j hj,hv j (Finset.mem_insert_of_mem hj),hsym j i,hwr j hj,
      Finset.mul_sum,add_comm]
    simp only [mul_add,Finset.sum_add_distrib]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _)

end CharTwo.Vertex.Stage.Residue
