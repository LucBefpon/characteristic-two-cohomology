import PhaseTwo.ACSpinDataWeights

/-!
# The central characters and the spin orbits detect every toral direction

An additive functional vanishing on the selected weight orbits vanishes
on the first two roots by reflection. The integral formulas for the
fundamental weights now give representatives killed at every node.
Only a central character is left after subtracting their combination.
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {i m j k : Node d} {a b c : F.P}

variable {χ : F.P →+ K}

theorem fundamental_separates (hc : ∀ x, CentralWeight d x → χ x = 0)
    (h : ∀ i : Node d, ∃ a : F.P, Fundamental d i a ∧ χ a = 0) (x : F.P) : χ x = 0 := by
  choose v hv hzero using h
  let f (i : Node d) := Lattice.pair x (d.coroot i.val) • v i
  have he : CentralWeight d (x - ∑ i, f i) := by
    intro j
    rw [sub_pair,sum_pair,Finset.sum_eq_single j]
    · rw [show f j = _ from rfl,smul_pair,hv,ite_eq_left rfl,mul_one,sub_self]
    · intro i _ hij
      rw [show f i = _ from rfl,smul_pair,hv,ite_eq_right hij,mul_zero]
    exact fun ht => (ht (Finset.mem_univ j)).elim
  have hh := hc _ he
  rw [map_sub,map_sum,Finset.sum_eq_zero,sub_zero] at hh
  · exact hh
  exact fun i _ => by rw [show f i = _ from rfl,map_zsmul,hzero,smul_zero]

variable [IsAlgClosed K]

theorem SpinFrame.separates (h : SpinFrame d i m j k) (ha : Fundamental d i a)
    (hb : Fundamental d j b) (hc : ∀ x, CentralWeight d x → χ x = 0)
    (hχa : Kills d χ a) (hχb : Kills d χ b) : ∀ x, χ x = 0 := by
  have hi := hχa.reflect i (by rw [ha,ite_eq_left rfl,Int.cast_one]; exact one_ne_zero)
  have hm := hi.reflect m (by
    change (cartan d i m : K) ≠ 0
    rw [off_entry,ite_eq_right (spin_ne h.im),h.im,zero_sub,Int.cast_neg,Int.cast_one]
    exact neg_ne_zero.mpr one_ne_zero)
  let c := a+a-i.val
  have hc' : Fundamental d m c := h.middle_weight ha
  have hχc : χ c = 0 := by rw [show c = _ from rfl,map_sub,map_add,hχa.value,hi.value,zero_add,sub_self]
  apply fundamental_separates hc
  intro z
  rcases h.all z with rfl|rfl|rfl|rfl
  · exact ⟨_,ha,hχa.value⟩
  · exact ⟨_,hc',hχc⟩
  · exact ⟨_,hb,hχb.value⟩
  exact ⟨_,h.last_weight ha hb hc',by
    rw [map_sub,map_sub,map_sub,map_add,hχc,hm.value,hχa.value,hχb.value]
    simp⟩

def spinOrderList (i j k : Node d) : List (Node d) :=
  if i = j then [i,k] else [i,j,k]

omit [IsAlgClosed K] in
theorem spin_order (i j k : Node d) :
    SpinOrder i j k (spinOrderList i j k) ∧ SpinOrder j i k (spinOrderList i j k) := by
  by_cases h : i = j
  · subst j
    exact ⟨.inl ⟨rfl,ite_eq_left rfl⟩,.inl ⟨rfl,ite_eq_left rfl⟩⟩
  exact ⟨.inr ⟨h,.inl (ite_eq_right h)⟩,.inr ⟨Ne.symm h,.inr (.inl (ite_eq_right h))⟩⟩

theorem SpinFrame.data (h : SpinFrame d i m j k) (hsat : SimpleSaturated d) : SpinData d := by
  obtain ⟨a,ha⟩ := h.first hsat
  obtain ⟨b,hb⟩ := h.swap.first hsat
  obtain ⟨hi,hj⟩ := spin_order i j k
  have ha' : SpinWeight d m (spinOrderList i j k) a := ⟨i,j,k,h,hi,ha⟩
  have hb' : SpinWeight d m (spinOrderList i j k) b := ⟨j,i,k,h.swap,hj,hb⟩
  exact ⟨m,_,⟨a,ha'⟩,fun _ hc hχ => h.separates ha hb hc (hχ _ ha') (hχ _ hb')⟩

end
end CharTwo.PhaseTwo.AC
