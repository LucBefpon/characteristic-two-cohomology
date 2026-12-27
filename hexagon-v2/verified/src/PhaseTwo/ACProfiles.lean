import PhaseTwo.ACVisible

/-! # The eight weights and their simple coroot pairings -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


variable {i m j k : Node d}

def spinWeights (i m j k : Node d) (lam : F.P) : Vec F.P :=
  ![lam-i.val-m.val-j.val-k.val-m.val-i.val,
    lam-i.val-m.val-j.val-k.val-m.val,
    lam-i.val-m.val-j.val-k.val,
    lam-i.val-m.val-k.val,
    lam-i.val-m.val-j.val,
    lam-i.val-m.val,
    lam-i.val,
    lam]

def coincide (i j : Node d) : ℤ := if i = j then 1 else 0

structure Marks (i m j k : Node d) (μ : F.P) (a b c e : ℤ) : Prop where
  first : Lattice.pair μ (d.coroot i.val) = a
  middle : Lattice.pair μ (d.coroot m.val) = b
  third : Lattice.pair μ (d.coroot j.val) = c
  fourth : Lattice.pair μ (d.coroot k.val) = e

structure Profiles (i m j k : Node d) (lam : F.P) : Prop where
  p0 : Marks i m j k (spinWeights i m j k lam 0) (-1) 0 (-(coincide i j)) 0
  p1 : Marks i m j k (spinWeights i m j k lam 1) 1 (-1) (coincide i j) 0
  p2 : Marks i m j k (spinWeights i m j k lam 2) (-(coincide i j)) 1 (-1) (-1)
  p3 : Marks i m j k (spinWeights i m j k lam 3) (coincide i j) 0 1 (-1)
  p4 : Marks i m j k (spinWeights i m j k lam 4) (-(coincide i j)) 0 (-1) 1
  p5 : Marks i m j k (spinWeights i m j k lam 5) (coincide i j) (-1) 1 1
  p6 : Marks i m j k (spinWeights i m j k lam 6) (-1) 1 (-(coincide i j)) 0
  p7 : Marks i m j k (spinWeights i m j k lam 7) 1 0 (coincide i j) 0

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem entry_pair (i j : Node d) :
    Lattice.pair i.val (d.coroot j.val) = (if i = j then 2 else 0) - off d i j :=
  off_entry i j

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem edge_ne {i j : Node d} (he : off d i j = 1) : i ≠ j := by
  rintro rfl
  rw [off_diag] at he
  contradiction

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem SpinFrame.profiles (h : SpinFrame d i m j k) (hl : Fundamental d i lam) :
    Profiles i m j k lam := by
  unfold Fundamental at hl
  have him := edge_ne h.im
  have hjm := edge_ne h.jm
  have hkm := edge_ne h.km
  have hji := (off_zero i j).mp h.zero_ij
  have hki := (off_zero i k).mp h.zero_ik
  have hkj := (off_zero j k).mp h.zero_jk
  have hij := h.zero_ij
  have hik := h.zero_ik
  have hjk := h.zero_jk
  by_cases e : i = j
  · subst j
    constructor <;> constructor <;>
      simp [spinWeights,sub_pair,hl,entry_pair,off_diag,h.im,h.km,h.mi,h.mk',hik,hki,
        him,Ne.symm him,hkm,Ne.symm hkm,h.ik,Ne.symm h.ik,coincide]
  constructor <;> constructor <;>
    simp [spinWeights,sub_pair,hl,entry_pair,off_diag,h.im,h.jm,h.km,h.mi,h.mj,h.mk',
      hij,hik,hjk,hji,hki,hkj,him,Ne.symm him,hjm,Ne.symm hjm,hkm,Ne.symm hkm,
      h.ik,Ne.symm h.ik,h.jk,Ne.symm h.jk,e,Ne.symm e,coincide]

theorem Fundamental.dominant (h : Fundamental d i lam) (red : G.Reductive) : d.Dominant lam := by
  apply (d.dominant_iff_simple red lam).mpr
  intro a ha
  have h' := h ⟨a,ha⟩
  change Lattice.pair lam (d.coroot a) = _ at h'
  rw [h']
  split <;> decide

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem spin_square (i m j k : Node d) (lam : F.P) :
    spinWeights i m j k lam 3 - j.val = spinWeights i m j k lam 2 := by
  change lam - i.val - m.val - k.val - j.val = lam - i.val - m.val - j.val - k.val
  abel

end
end CharTwo.PhaseTwo.AC
