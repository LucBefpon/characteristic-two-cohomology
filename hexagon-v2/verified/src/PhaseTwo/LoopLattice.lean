import PhaseTwo.LoopWeight

/-!
# Detecting an unsaturated simple coroot lattice on a Levi face

Choose an opposition-invariant vector of zeros and ones representing
twice an anti-fixed cocharacter of the Levi. A scaled ambient fundamental
weight reads off one of the nonzero coefficients. Its scale is even,
and its pairing with that cocharacter is exactly half of the scale.
-/
namespace PhaseTwo.Loop
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Splitting CharTwo.PhaseTwo.AC
open CharTwo.AstraSprint.Levi CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B}
    {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] F.P} {μ : F.Y}

theorem detect (hs : d.RootSupport) (h : LeviFace d ι dL e μ)
    {y : FL.Y} {v : Node dL → ℤ} (hv : coSum dL v = (2:ℤ) • y)
    {i : Node dL} (hi : v i = 1) :
    ∃ (m : ℕ) (a : F.P), 0 < m ∧ d.Dominant a ∧
      (∀ j ∈ simpleRoots d.roots, Lattice.pair a (d.coroot j) = 0 ∨
        Lattice.pair a (d.coroot j) = (↑(2*m : ℕ) : ℤ)) ∧
      Lattice.pair (e.symm a) y = (m : ℤ) := by
  obtain ⟨n,a,hn,ha⟩ := fundamental hs (h.node i)
  have hp (j : Node dL) : Lattice.pair (e.symm a) (dL.coroot j.val) =
      if i = j then (n : ℤ) else 0 := by
    rw [← h.pair (node_root j),e.apply_symm_apply]
    exact (ha (h.node j)).trans (by simp only [h.node_injective.eq_iff])
  have he : 2 * Lattice.pair (e.symm a) y = n := by
    rw [← pair_smul,← hv,pair_coSum,Finset.sum_eq_single i]
    · rw [hi,one_mul,hp,ite_eq_left rfl]
    · intro j _ hj
      rw [hp,ite_eq_right (Ne.symm hj),mul_zero]
    exact fun hx => (hx (Finset.mem_univ i)).elim
  let m := (Lattice.pair (e.symm a) y).toNat
  have hmn : 2*m = n := by unfold m; omega
  refine ⟨m,a,by omega,(hs.positive.dominant_simple a).mpr ?_,?_,by omega⟩
  · intro b hb
    have he' := ha ⟨b,hb⟩
    change Lattice.pair a (d.coroot b) = _ at he'
    rw [he']
    split <;> omega
  intro b hb
  have he' := ha ⟨b,hb⟩
  change Lattice.pair a (d.coroot b) = _ at he'
  rw [he',hmn]
  split <;> simp

theorem witness [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (red : G.Reductive) (redL : L.Reductive) (h : LeviFace d ι dL e μ)
    (hn : ¬ SimpleSaturated dL) :
    ∃ (_w : dL.Representative) (y : FL.Y) (m : ℕ) (a : F.P),
      dualW0 dL y = -y ∧ 0 < m ∧ d.Dominant a ∧
      (∀ j ∈ simpleRoots d.roots, Lattice.pair a (d.coroot j) = 0 ∨
        Lattice.pair a (d.coroot j) = (↑(2*m : ℕ) : ℤ)) ∧
      Lattice.pair (e.symm a) y = (m : ℤ) := by
  let := redL.domain
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨rL,hL⟩ := root_structure K L redL FL dL
  have hs := rL.spaces hL
  let w := hs.longestRepresentative rL.central
  obtain ⟨y,v,i,hy,hv,hi⟩ := anti_half rL.support hL (hs.lattice rL.central) w hn
  obtain ⟨m,a,hm,hd,ha,hp⟩ := detect rank.support h hv hi
  exact ⟨w,y,m,a,hy,hm,hd,ha,hp⟩

end
end PhaseTwo.Loop
