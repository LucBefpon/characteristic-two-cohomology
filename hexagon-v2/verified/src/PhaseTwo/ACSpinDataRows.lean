import PhaseTwo.ACOuter

/-!
# The Cartan rows in a spin frame

The two arm labels i and j are equal in B₃. Keeping both in the
formula for the middle row accounts for its entry of multiplicity two.
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {i m j k : Node d} {a b c : F.P}

theorem spin_ne {x z : Node d} (h : off d x z = 1) : x ≠ z := by
  rintro rfl
  rw [off_diag] at h
  omega

theorem SpinFrame.swap [IsAlgClosed K] (h : SpinFrame d i m j k) : SpinFrame d j m i k := by
  refine ⟨fun z => ?_,h.jk,h.ik,h.jm,h.im,h.km,?_,?_,h.mk',?_,h.zero_jk,h.zero_ik⟩
  · rcases h.all z with he|he|he|he
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inl he)
    · exact Or.inl he
    exact Or.inr (Or.inr (Or.inr he))
  · simpa only [eq_comm] using h.mj
  · simpa only [eq_comm] using h.mi
  · exact (off_zero i j).mp h.zero_ij

variable [IsAlgClosed K]

theorem SpinFrame.leaf (h : SpinFrame d i m j k) {x : Node d}
    (hx : x = i ∨ x = j ∨ x = k) (z : Node d) :
    cartan d x z = (if x = z then 2 else 0) - (if m = z then 1 else 0) := by
  have hmi := (spin_ne h.im).symm
  have hmj := (spin_ne h.jm).symm
  have hmk := (spin_ne h.km).symm
  rw [off_entry]
  apply congrArg ((if x = z then (2 : ℤ) else 0) - ·)
  rcases h.all z with rfl|rfl|rfl|rfl
  · rw [ite_eq_right hmi]
    rcases hx with rfl|rfl|rfl
    · exact off_diag _
    · exact (off_zero _ _).mp h.zero_ij
    exact (off_zero _ _).mp h.zero_ik
  · rw [ite_eq_left rfl]
    rcases hx with rfl|rfl|rfl
    · exact h.im
    · exact h.jm
    exact h.km
  · rw [ite_eq_right hmj]
    rcases hx with rfl|rfl|rfl
    · exact h.zero_ij
    · exact off_diag _
    exact (off_zero _ _).mp h.zero_jk
  rw [ite_eq_right hmk]
  rcases hx with rfl|rfl|rfl
  · exact h.zero_ik
  · exact h.zero_jk
  exact off_diag _

omit [IsAlgClosed K] in
theorem SpinFrame.middle (h : SpinFrame d i m j k) (z : Node d) :
    cartan d m z = (if m = z then 2 else 0) - (if i = z then 1 else 0) -
      (if j = z then 1 else 0) - (if k = z then 1 else 0) := by
  have him := spin_ne h.im
  have hjm := spin_ne h.jm
  have hkm := spin_ne h.km
  rw [off_entry]
  rcases h.all z with rfl|rfl|rfl|rfl
  · rw [h.mi,ite_eq_left rfl,ite_eq_right h.ik.symm]
    rw [ite_eq_right him.symm]
    by_cases he : z = j
    · rw [ite_eq_left he,ite_eq_left he.symm]
      decide
    rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
    decide
  · rw [off_diag,ite_eq_right him,ite_eq_right hjm,ite_eq_right hkm]
    ring
  · rw [h.mj,ite_eq_left rfl,ite_eq_right h.jk.symm]
    rw [ite_eq_right hjm.symm]
    split <;> decide
  rw [h.mk',ite_eq_left rfl,ite_eq_right h.ik,ite_eq_right h.jk]
  ring

end
end CharTwo.PhaseTwo.AC
