import PhaseTwo.ACSpinDataRows

/-!
# Fundamental weights in the given lattice

The vector 2i + 2m + j + k has the simple pairings of twice the
selected fundamental weight, including the folded case i = j.
Subtract its appropriate multiple from the odd weight lift. The other
fundamental weights are then obtained by integral row identities.
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {i m j k : Node d} {a b c : F.P}

def twiceSpin (i m j k : Node d) : F.P :=
  i.val + i.val + m.val + m.val + j.val + k.val

variable [IsAlgClosed K]

theorem SpinFrame.twice (h : SpinFrame d i m j k) (z : Node d) :
    Lattice.pair (twiceSpin i m j k) (d.coroot z.val) = if i = z then 2 else 0 := by
  simp only [twiceSpin,add_pair]
  change cartan d i z + cartan d i z + cartan d m z + cartan d m z +
    cartan d j z + cartan d k z = _
  rw [h.leaf (x := i) (Or.inl rfl),h.leaf (x := j) (Or.inr (Or.inl rfl)),
    h.leaf (x := k) (Or.inr (Or.inr rfl)),h.middle]
  split_ifs <;> omega

theorem SpinFrame.first (h : SpinFrame d i m j k) (hsat : SimpleSaturated d) :
    ∃ a : F.P, Fundamental d i a := by
  obtain ⟨w⟩ := oddWeights_iff_saturated.mpr hsat
  refine ⟨w.weight i - (w.r : ℤ) • twiceSpin i m j k,?_⟩
  intro z
  rw [sub_pair,smul_pair,h.twice,w.pair]
  split <;> omega

theorem SpinFrame.middle_weight (h : SpinFrame d i m j k) (ha : Fundamental d i a) :
    Fundamental d m (a+a-i.val) := by
  intro z
  rw [sub_pair,add_pair,ha]
  change _ + _ - cartan d i z = _
  rw [h.leaf (Or.inl rfl)]
  split_ifs <;> omega

omit [IsAlgClosed K] in
theorem SpinFrame.last_weight (h : SpinFrame d i m j k) (ha : Fundamental d i a)
    (hb : Fundamental d j b) (hc : Fundamental d m c) :
    Fundamental d k (c+c-m.val-a-b) := by
  intro z
  rw [sub_pair,sub_pair,sub_pair,add_pair,ha,hb,hc]
  change _ + _ - cartan d m z - _ - _ = _
  rw [h.middle]
  split_ifs <;> omega

end
end CharTwo.PhaseTwo.AC
