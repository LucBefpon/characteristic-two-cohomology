import PhaseTwo.RepSigns

/-!
# Dominant differences for an open involution

The difference of the positive-root sum and its translate is regular
off the fixed roots. Large multiples make all prescribed differences
dominant while preserving reversal by the involution.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}


variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem fixed_pair (hn : F.Implements n w.toLinearMap)
    {a : F.P} (ha : a ∈ d.roots) (hw : w a = a) (x : F.P) :
    Lattice.pair (w x) (d.coroot a) = Lattice.pair x (d.coroot a) :=
  signed_pair d w.toLinearMap w.symm.toLinearMap w.symm_apply_apply ha ha
    (F.normalizerMaps.mul_mem
      (F.normalizerMaps.mul_mem ⟨_,hn⟩ (d.reflection_normalizes _ ha)) ⟨_,hn.inv_equiv⟩) hw x

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem moved_pair (hs : d.RootSupport) (hn : F.Implements n w.toLinearMap)
    (hi : w.symm = w) {a : F.P} (ha : a ∈ d.roots) (hw : -w a ∈ d.roots) :
    0 < Lattice.pair (d.rootSum - w d.rootSum) (d.coroot a) := by
  have h := negative_pair ha hn hw (w d.rootSum)
  have he : w (w d.rootSum) = d.rootSum := by
    conv_lhs => lhs; rw [← hi]
    exact w.symm_apply_apply _
  rw [he,neg_pair] at h
  rw [sub_pair,← h]
  have h₁ := sum_regular hs ha
  have h₂ := sum_regular hs hw
  omega

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem dominant_differences (hs : d.RootSupport) (hn : F.Implements n w.toLinearMap)
    (hi : w.symm = w) (hw : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (i : F.P) : ∃ a b : F.P, d.Dominant a ∧ w a = -a ∧ d.Dominant b ∧
      w b = -b ∧ i - w i = a - b := by
  let lam := i - w i
  let δ := d.rootSum - w d.rootSum
  let m := ∑ a ∈ d.roots, (Lattice.pair lam (d.coroot a)).natAbs
  have hsq (x : F.P) : w (w x) = x := by
    conv_lhs => lhs; rw [← hi]
    exact w.symm_apply_apply _
  have hlam : w lam = -lam := by rw [show lam = i - w i from rfl,map_sub,hsq,neg_sub]
  have hδ : w δ = -δ := by dsimp only [δ]; rw [map_sub,hsq,neg_sub]
  have hm : w (m • δ) = -(m • δ) := by rw [map_nsmul,hδ,smul_neg]
  have hzero {a : F.P} (ha : a ∈ d.roots) (he : w a = a) (x : F.P) :
      Lattice.pair (x - w x) (d.coroot a) = 0 := by
    rw [sub_pair,fixed_pair hn ha he,sub_self]
  have hd : d.Dominant (m • δ) := by
    intro a ha
    rw [← natCast_zsmul,smul_pair]
    apply mul_nonneg (Int.natCast_nonneg _)
    rcases hw a ha with he|he
    · exact (hzero ha he d.rootSum).ge
    exact (moved_pair hs hn hi ha he).le
  refine ⟨lam + m • δ,m • δ,?_,by rw [map_add,hlam,hm,neg_add],hd,hm,?_⟩
  · intro a ha
    rw [add_pair]
    rcases hw a ha with he|he
    · rw [show Lattice.pair lam (d.coroot a) = 0 from hzero ha he i,zero_add]
      exact hd a ha
    have hp : 0 < Lattice.pair δ (d.coroot a) := moved_pair hs hn hi ha he
    have hb : (Lattice.pair lam (d.coroot a)).natAbs ≤ m :=
      Finset.single_le_sum (f := fun b => (Lattice.pair lam (d.coroot b)).natAbs)
        (fun _ _ => Nat.zero_le _) ha
    rw [← natCast_zsmul,smul_pair]
    have hl : (m : ℤ) ≤ (m : ℤ) * Lattice.pair δ (d.coroot a) :=
      le_mul_of_one_le_right (by omega) (by omega)
    omega
  · exact (add_sub_cancel_right _ _).symm


end PhaseTwo.Rep
