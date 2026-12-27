import PhaseTwo.ACSubdiagramSelect

/-!
# Cutting out a prescribed subset of nodes by an integral cocharacter

Odd simultaneous fundamental weights prescribe the simple pairings of
a dominant character. The integral invariant metric takes its dual to
a dominant cocharacter with exactly the same vanishing set.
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

theorem metric_dual (d : F.Data) (v : F.P) :
    ∃ μ : F.Y, ∀ x : F.P, Lattice.pair x μ = d.metric x v := by
  let e : Fin F.rank → F.P := fun i => Pi.single i 1
  refine ⟨fun i => d.metric (e i) v,fun x => ?_⟩
  have he : (∑ i, x i • e i) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · rw [Pi.smul_apply,show e j j = 1 from Pi.single_eq_same _ _,smul_eq_mul,mul_one]
    · intro i _ hi
      rw [Pi.smul_apply,show e i j = 0 from Pi.single_eq_of_ne hi.symm _,smul_zero]
    exact fun h => (h (Finset.mem_univ j)).elim
  calc
    _ = ∑ i, d.metric (x i • e i) v :=
      Finset.sum_congr rfl fun i _ => (d.metric_smul _ _ _).symm
    _ = d.metric x v := by rw [← metric_sum_left,he]

theorem select_cocharacter (hs : d.RootSupport) (hsat : SimpleSaturated d)
    (S : Finset (Node d)) :
    ∃ μ : F.Y, DominantCochar d μ ∧ ∀ i : Node d, Lattice.pair i.val μ = 0 ↔ i ∈ S := by
  obtain ⟨w⟩ := oddWeights_iff_saturated.mpr hsat
  let u : Node d → ℤ := fun i => if i ∈ S then 0 else 1
  let v := ∑ i, u i • w.weight i
  obtain ⟨μ,hμ⟩ := metric_dual d v
  have h (i : Node d) : 0 ≤ Lattice.pair i.val μ ∧ (Lattice.pair i.val μ = 0 ↔ i ∈ S) := by
    have he := d.metric_pair (node_root i) v
    rw [d.metric_symm v i.val,← hμ] at he
    have hv : Lattice.pair v (d.coroot i.val) = u i * (↑(2*w.r+1 : ℕ) : ℤ) := w.pair_sum u i
    rw [hv] at he
    by_cases hi : i ∈ S
    · rw [show u i = 0 from ite_eq_left hi,zero_mul,zero_mul] at he
      exact ⟨by omega,iff_of_true (by omega) hi⟩
    rw [show u i = 1 from ite_eq_right hi,one_mul] at he
    have hp : 0 < (↑(2*w.r+1 : ℕ) : ℤ) := by omega
    have hpos := mul_pos hp (d.metric_pos ((d.positive _).mp (node_root i)).1)
    rw [he] at hpos
    exact ⟨by omega,iff_of_false (by omega) hi⟩
  refine ⟨μ,?_,fun i => (h i).2⟩
  exact root_induction hs.positive (fun x => 0 ≤ Lattice.pair x μ) (zero_pair _).ge
    (fun a b ha hb => by rw [add_pair]; exact add_nonneg ha hb)
    (fun i hi => (h ⟨i,hi⟩).1)

end
end CharTwo.PhaseTwo.AC
