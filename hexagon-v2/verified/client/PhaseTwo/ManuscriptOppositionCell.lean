import PhaseTwo.ManuscriptOppositionLift

/-!
# A regular cocharacter with a dense contraction cell

Part of the geometric input to Corollary 10.3 in arbitrary positive characteristic.
-/
namespace PhaseTwo.ManuscriptOpposition
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Torus
open CharTwo.Symbol PhaseTwo.ManuscriptPicard.Unipotent PhaseTwo.Manuscript.Forms
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} {π : Symbol.Action K (G.Point K) V}

variable [Infinite K] [Algebra.FiniteType K A] (T : G.Torus r) {η a : Lattice r} {v : G.lie}

theorem regular_line_exists (s : T.testWeights.Split π) [Module.Finite K V] :
    ∃ η : Lattice r, T.RegularLine η ∧ T.Orders s η := by
  classical
  let := finiteLie G
  obtain ⟨S,hS⟩ := T.indices_finite (ManuscriptBound.ad_split T)
  obtain ⟨R,hR⟩ := T.indices_finite s
  obtain ⟨η,hη⟩ := Lattice.separates (insert 0 (S ∪ R))
  refine ⟨η,fun i hi v hv hw h => hi ?_,fun i j x y hx hy h => ?_⟩
  · have hm : i ∈ S := hS i v (by rw [(ManuscriptBound.ad_split T).proj_same (T.test_eig_iff.mpr hw)];exact hv)
    exact hη (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm)) (Finset.mem_insert_self _ _)
      (h.trans (zero_pair η).symm)
  · exact hη (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hR i x hx)))
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hR j y hy))) h

omit [Algebra.FiniteType K A] in
theorem weight_cell (hs : T.SelfCentralizing) (hr : T.RegularLine η)
    (sm : G.Smooth) (sep : G.separating) (hw : T.Weight a v) (hn : v ≠ 0) : v ∈ T.cellDirections η := by
  by_cases ha : a = 0
  · subst a
    exact ⟨v,0,⟨_,T.line_velocity (hs _ hw),fun _ => T.torus_half _ ⟨_,rfl⟩⟩,
      Along.zero (T.half (-η)).one_mem,add_zero _⟩
  let p := weightPath T sm sep ha hw
  rcases lt_or_gt_of_ne (hr _ ha _ hn hw) with h|h
  · have h' : 0 < Lattice.pair a (-η) := by rw [reverse_pair];omega
    exact ⟨0,v,Along.zero (T.half η).one_mem,
      ⟨_,p.velocity,fun t => T.rising_half _ (p.rising h' t)⟩,zero_add _⟩
  exact ⟨v,0,⟨_,p.velocity,fun t => T.rising_half _ (p.rising h t)⟩,
    Along.zero (T.half (-η)).one_mem,add_zero _⟩

theorem cell_directions (hs : T.SelfCentralizing) (hr : T.RegularLine η)
    (sm : G.Smooth) (sep : G.separating) : G.AllDirections (T.cell η) := by
  intro x
  obtain ⟨S,w,hw,he⟩ := ad_expansion T x
  have hm : x ∈ T.cellDirections η := by
    rw [← he]
    exact (T.cellDirections η).sum_mem fun i hi => weight_cell T hs hr sm sep (hw i hi).1 (hw i hi).2
  obtain ⟨y,z,hy,hz,rfl⟩ := hm
  exact hy.mul hz

end
end PhaseTwo.ManuscriptOpposition
