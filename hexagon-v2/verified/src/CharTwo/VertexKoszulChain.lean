import CharTwo.VertexKoszulRelations

/-!
# Regularity of another homogeneous system of parameters

A regular sequence of full length contained in the new parameter ideal
forces all the first Koszul relations of each subfamily to be trivial.
Applying this to one relation involving a new parameter gives the
successive cancellation assertions for the sequence in any order.
-/

noncomputable section
namespace CharTwo.Vertex.Stage.Residue

open Regular
set_option autoImplicit false

variable {ι K R : Type} [Field K] [CommRing R] [Algebra K R] [DecidableEq ι]
    {r : ι → R} {T : Finset ι} {H : ℤ → R → Prop} {d : ℤ}

theorem write_sum {x : R} (h : x ∈ generated r T) :
    ∃ c : ι → R, (∑ i ∈ T, r i*c i) = x := by
  change x ∈ Submodule.span R (r '' (T : Set ι)) at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,hi,rfl⟩ := hy
    refine ⟨fun j => if i = j then 1 else 0,?_⟩
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,ite_eq_left (show i ∈ T from hi)]
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c,rfl⟩ := hx
    obtain ⟨e,rfl⟩ := hy
    exact ⟨fun i => c i+e i,by rw [← Finset.sum_add_distrib];simp only [mul_add]⟩
  | smul a x _ hx =>
    obtain ⟨c,rfl⟩ := hx
    refine ⟨fun i => a*c i,?_⟩
    rw [smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (G : Grading (algebraMap K R) H)
include G

theorem Relations.cancel [CharP R 2] {i : ι} (hi : i ∉ T) (hr : ∀ j, H d (r j))
    (h : Relations r (insert i T) H) (x : R) (hx : r i*x ∈ generated r T) :
    x ∈ generated r T := by
  obtain ⟨c,hc⟩ := write_sum hx
  let b (j) := if j = i then x else c j
  have hbi : b i = x := ite_eq_left rfl
  have hb : ∑ j ∈ insert i T, r j*b j = 0 := by
    rw [Finset.sum_insert hi,hbi]
    have he : ∑ j ∈ T, r j*b j = r i*x := by
      refine Eq.trans ?_ hc
      apply Finset.sum_congr rfl
      intro j hj
      rw [show b j = c j from ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [he,CharTwo.add_self_eq_zero]
  obtain ⟨S,hS⟩ := G.decompose x
  rw [← hS]
  apply Ideal.sum_mem
  intro q _
  have hz : ∑ j ∈ insert i T, r j*G.proj q (b j) = 0 := by
    have he := congrArg (G.proj (d+q)) hb
    rw [map_sum,map_zero] at he
    refine Eq.trans ?_ he
    apply Finset.sum_congr rfl
    intro j _
    rw [G.times (hr _),add_sub_cancel_left]
  obtain ⟨u,hu,_,he⟩ := h q _ (fun j => G.homogeneous _ _) hz
  have hm := he i (Finset.mem_insert_self _ _)
  dsimp only at hm
  rw [hbi,Finset.sum_insert hi,hu,mul_zero,zero_add] at hm
  rw [hm]
  exact Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ (generator_mem _ hj)

variable [Fintype ι]

theorem Relations.restrict (hd : 0 < d) (hr : ∀ j, H d (r j))
    (h : Relations r Finset.univ H) (S : Finset ι) : Relations r S H := by
  suffices aux : ∀ U : Finset ι, Relations r (Finset.univ \ U) H by
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] using aux (Finset.univ \ S)
  intro U
  induction U using Finset.induction_on with
  | empty => rwa [Finset.sdiff_empty]
  | insert i U hi ih =>
    have hm : i ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
    rw [Finset.sdiff_insert]
    apply Relations.delete G (Finset.notMem_erase _ _) hd hr
    rwa [Finset.insert_erase hm]

theorem Sequence.chain [CharP R 2] {L : Ideal R} (h : Sequence r L ⊥ (Fintype.card ι))
    (hd : 0 < d) (hr : ∀ j, H d (r j)) : Chain r ∅ := by
  suffices aux : ∀ U : Finset ι, Chain r (Finset.univ \ U) by
    simpa only [Finset.sdiff_self] using aux Finset.univ
  intro U
  induction U using Finset.induction_on with
  | empty => rw [Finset.sdiff_empty];exact Chain.done
  | insert i U hi ih =>
    have hm : i ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
    rw [Finset.sdiff_insert]
    apply Chain.step i (Finset.notMem_erase _ _)
    · exact Relations.cancel G (Finset.notMem_erase _ _) hr
        ((h.relations H).restrict G hd hr _)
    rwa [Finset.insert_erase hm]

end CharTwo.Vertex.Stage.Residue
