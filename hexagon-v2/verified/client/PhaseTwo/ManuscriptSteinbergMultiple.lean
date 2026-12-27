import PhaseTwo.ManuscriptSteinbergWall

/-! # A positive multiple of each fundamental character is a principal determinant -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

variable [Infinite K]

namespace Highest
variable (V : Highest F)

def chamber (d : F.Data) (b : F.P) : Finset V.I :=
  Finset.univ.filter fun j => 0 < d.metric (V.wt j) b

theorem chamber_closed {b a : F.P} (ha : 0 ≤ d.metric a b) :
    V.ClosedFor (V.chamber d b) a := by
  intro i j hj n hn he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [he,d.index_metric_add,d.metric_smul]
  exact add_pos_of_pos_of_nonneg (Finset.mem_filter.mp hj).2 (mul_nonneg hn.le ha)

theorem chamber_cut {b : F.P} (hb : d.Dominant b) : V.IsCut (V.chamber d b) d :=
  fun _ ha => V.chamber_closed ((metric_nonneg_iff ha b).mpr (hb _ ha))

theorem chamber_positive {b : F.P} (hb : b ≠ 0) {j : V.I} (hj : V.wt j = b) :
    0 < d.metric (V.mass (V.chamber d b)) b := by
  rw [mass,CharTwo.Extension.FaceData.metric_sum_left]
  have hm : j ∈ V.chamber d b :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hj]; exact d.metric_pos hb⟩
  exact Finset.sum_pos (fun i hi => (Finset.mem_filter.mp hi).2) ⟨j,hm⟩

end Highest

namespace System
variable (D : System d) (i : Fin F.rank) (V : Highest F)

theorem chamber_mass :
    V.mass (V.chamber d (D.ω i)) = D.pairingAt (V.mass (V.chamber d (D.ω i))) i • D.ω i := by
  let S := V.chamber d (D.ω i)
  calc
    _ = ∑ j, D.pairingAt (V.mass S) j • D.ω j := (D.basis _).symm
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        have ha := (mem_simpleRoots.mp (D.simple j)).1
        have he : d.metric (D.α j) (D.ω i) = 0 := by
          have h := d.metric_pair ha (D.ω i)
          rw [D.pairing,ite_eq_right hj,zero_mul,d.metric_symm] at h
          omega
        have hn : D.pairingAt (V.mass S) j = 0 :=
          V.pairing_zero S (D.pin j) ha (V.chamber_closed he.ge)
            (V.chamber_closed (by rw [d.metric_neg,he,neg_zero]))
        rw [hn,zero_smul]
      · exact fun hx => (hx (Finset.mem_univ _)).elim

theorem multiple (sep : G.separating) (hi : d.Dominant (D.ω i)) :
    ∃ m : ℕ, 0 < m ∧ BigCell.Realizes d (m • D.ω i) := by
  obtain ⟨W,j,hj⟩ := BigCell.carries sep d (D.ω i)
  have hn : D.ω i ≠ 0 := fun h => (D.regular i).ne' (by rw [h,d.height_zero])
  let m := D.pairingAt (W.mass (W.chamber d (D.ω i))) i
  have hp : 0 < m := by
    have h := W.chamber_positive (d := d) hn hj
    rw [D.chamber_mass i W,d.metric_smul] at h
    exact pos_of_mul_pos_left h (d.metric_nonneg _)
  refine ⟨m.toNat,by omega,?_⟩
  have h := W.realize _ (W.chamber_cut hi)
  rw [D.chamber_mass] at h
  rw [← natCast_zsmul,Int.toNat_of_nonneg hp.le]
  exact h

end System

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
