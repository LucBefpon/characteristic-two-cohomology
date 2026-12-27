import PhaseTwo.ACSubdiagramTriangle

/-!
# Extracting a two-, three- or four-node subdiagram

At a violating row the sum is three, and every edge points back with
multiplicity one. Its partitions are 3, 2 + 1 and 1 + 1 + 1.
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

inductive Patch (d : F.Data) : Finset (Node d) → Prop where
  | g2 (s m : Node d) (sm : off d s m = 1) (ms : off d m s = 3) :
      Patch d {s,m}
  | b3 (i m s : Node d) (ne : i ≠ s) (im : off d i m = 1) (mi : off d m i = 1)
      (ms : off d m s = 2) (sm : off d s m = 1) (isZero : off d i s = 0) :
      Patch d {i,m,s}
  | d4 (i m j k : Node d) (ne : i ≠ j ∧ i ≠ k ∧ j ≠ k)
      (im : off d i m = 1) (mi : off d m i = 1)
      (jm : off d j m = 1) (mj : off d m j = 1)
      (km : off d k m = 1) (mk : off d m k = 1)
      (ij : off d i j = 0) (ik : off d i k = 0) (jk : off d j k = 0) :
      Patch d {i,m,j,k}

theorem pick_neighbor (hs : d.RootSupport) (m : Node d) (S : Finset (Node d))
    (h : 0 < ∑ i ∈ S, off d m i) :
    ∃ i ∈ S, 0 < off d m i ∧ off d m i ≤ ∑ j ∈ S, off d m j := by
  have hex : ∃ i ∈ S, 0 < off d m i := by
    by_contra! hn
    exact h.not_ge (Finset.sum_nonpos hn)
  obtain ⟨i,hi,hp⟩ := hex
  exact ⟨i,hi,hp,Finset.single_le_sum (f := off d m) (fun j _ => off_nonneg hs m j) hi⟩

theorem select_patch (hs : d.RootSupport) (hn : ¬ RowBound d) :
    ∃ S, Patch d S := by
  obtain ⟨m,hm⟩ := not_forall.mp hn
  obtain ⟨ht,hback⟩ := row_three hs (lt_of_not_ge hm)
  obtain ⟨i,hi,pi,bi⟩ := pick_neighbor hs m Finset.univ (by omega)
  by_cases h3 : off d m i = 3
  · exact ⟨_,.g2 i m (hback i pi) h3⟩
  let S := Finset.univ.erase i
  have hs₁ : ∑ j ∈ S, off d m j + off d m i = 3 :=
    (Finset.sum_erase_add _ (off d m) hi).trans ht
  obtain ⟨j,hj,pj,bj⟩ := pick_neighbor hs m S (by omega)
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hz := neighbors_orthogonal hs hij pi pj
  by_cases h2 : off d m i = 2
  · exact ⟨_,.b3 j m i hij.symm (hback j pj) (by omega) h2 (hback i pi) ((off_zero i j).mp hz)⟩
  by_cases h2' : off d m j = 2
  · exact ⟨_,.b3 i m j hij (hback i pi) (by omega) h2' (hback j pj) hz⟩
  have hs₂ := Finset.sum_erase_add S (off d m) hj
  obtain ⟨k,hk,pk,bk⟩ := pick_neighbor hs m (S.erase j) (by omega)
  obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hk
  have hik := (Finset.mem_erase.mp hk').1.symm
  exact ⟨_,.d4 i m j k ⟨hij,hik,hkj.symm⟩ (hback i pi) (by omega)
    (hback j pj) (by omega) (hback k pk) (by omega) hz
    (neighbors_orthogonal hs hik pi pk) (neighbors_orthogonal hs hkj.symm pj pk)⟩

end
end CharTwo.PhaseTwo.AC
