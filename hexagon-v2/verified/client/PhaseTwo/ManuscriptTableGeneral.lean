import PhaseTwo.ManuscriptOrbitPairsOccurrence

/-!
# The two simple-root cases in the table after Corollary 9.3

For the types in the table, opposition is trivial and there are two
simple roots. Deleting one node contributes one positive root to the
subsystem and leaves one opposition orbit.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span

variable {a : F.P}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem sub_single (hd : d.NoDouble) (ha : a ∈ simpleRoots d.roots) :
    subsystem d {a} = {a} := by
  have ha' := (mem_simpleRoots.mp ha).1
  ext b
  rw [mem_subsystem,Finset.mem_singleton]
  constructor
  · rintro ⟨h,hb⟩
    rw [Finset.coe_singleton,AddSubmonoid.mem_closure_singleton] at hb
    obtain ⟨n,rfl⟩ := hb
    rcases n with _ | _ | n
    · rw [zero_smul] at h
      exact False.elim ((d.positive 0 |>.mp h).1 rfl)
    · exact one_smul ℕ a
    · rw [← natCast_zsmul] at h
      exact False.elim (hd.multiple ha' _ (by omega) h)
  · rintro rfl
    exact ⟨ha',AddSubmonoid.subset_closure (Finset.mem_singleton_self _)⟩

private theorem cascade_exists {r : ℕ} {S C : Finset (Lattice r)}
    {c : Lattice r → Lattice r} (h : Cascade c S C) (hne : S.Nonempty) : C.Nonempty := by
  cases h with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | step h _ => exact ⟨_,Finset.mem_insert_self _ _⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem single_action (h : d.RootSupport) (hd : d.NoDouble) (hw : ∀ i, d.w₀ i = -i)
    (hj : OppositionStable d {a}) (i : F.P) :
    wOppFace h hj i = -d.rootReflection a i := by
  have ha : a ∈ simpleRoots d.roots := hj.1 (Finset.mem_singleton_self _)
  have hc := faceCascade_cascade h hj.1
  rw [sub_single hd ha] at hc
  obtain ⟨b,hb⟩ := cascade_exists hc (Finset.singleton_nonempty _)
  have he : faceCascade h hj.1 = {a} := by
    have hba := Finset.mem_singleton.mp (hc.subset hb)
    exact Finset.Subset.antisymm hc.subset (Finset.singleton_subset_iff.mpr (hba ▸ hb))
  rw [wOppFace_apply,hw,w_J_apply,he,reflectSum,Finset.sum_singleton,reflection_apply]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem count (hw : ∀ i, d.w₀ i = -i) (J : Finset F.P) :
    r_J d J = (simpleRoots d.roots \ J).card := by
  have hi : Function.Injective (oppOrbit d) := by
    intro a b h
    simpa only [oppOrbit,hw,neg_neg,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
      Finset.singleton_inj] using h
  exact Finset.card_image_of_injective _ hi

theorem single (red : G.Reductive) (h : d.RootSupport) (hw : ∀ i, d.w₀ i = -i)
    (hr : d.r = 2) (ha : a ∈ simpleRoots d.roots) :
    ∃ hj : OppositionStable d {a}, let w := wOppFace h hj
      (∀ i, w i = -d.rootReflection a i) ∧
      (∀ b ∈ ({a} : Finset F.P), w b = b) ∧ p_w d w = d.N - 1 ∧ r_w w = 1 := by
  obtain ⟨_,hd,e,⟨p⟩⟩ := reductive_root_hypotheses d red
  have hj : OppositionStable d {a} := ⟨Finset.singleton_subset_iff.mpr ha,
    fun b hb => by rw [hw,neg_neg]; exact hb⟩
  have hs := single_action h hd hw hj
  have hf : ∀ b ∈ ({a} : Finset F.P), wOppFace h hj b = b := by
    intro b hb
    rw [Finset.mem_singleton.mp hb,hs,reflection_neg _ _ (mem_simpleRoots.mp ha).1,neg_neg]
  have he := (reductive_face_empty d red).2.2.2.1.trans hr
  rw [count hw,Finset.sdiff_empty] at he
  refine ⟨hj,hs,hf,?_,?_⟩
  · rw [p_w_wOppFace h (h.opposes e) e p hj hf,N_J,sub_single hd ha,Finset.card_singleton]
  rw [r_w_wOppFace h (h.opposes e) e p hj hf,count hw,Finset.card_sdiff_of_subset hj.1,
    he,Finset.card_singleton]

theorem empty (red : G.Reductive) (h : d.RootSupport) (hw : ∀ i, d.w₀ i = -i)
    (hr : d.r = 2) :
    ∃ hj : OppositionStable d ∅, let w := wOppFace h hj
      w = d.w₀ ∧ p_w d w = d.N ∧ r_w w = 2 := by
  obtain ⟨_,_,e,⟨p⟩⟩ := reductive_root_hypotheses d red
  have hj : OppositionStable d ∅ := ⟨Finset.empty_subset _,
    fun b hb => by rw [hw,neg_neg]; exact hb⟩
  have hf : ∀ b ∈ (∅ : Finset F.P), wOppFace h hj b = b := by simp
  have he := reductive_face_empty d red
  have hc := faceCascade_subset h hj.1
  rw [Finset.card_eq_zero.mp (show (subsystem d ∅).card = 0 from he.2.1)] at hc
  refine ⟨hj,?_,?_,?_⟩
  · apply LinearEquiv.ext
    intro i
    rw [wOppFace_apply,w_J_apply,Finset.subset_empty.mp hc,reflectSum,Finset.sum_empty,sub_zero]
  · rw [p_w_wOppFace h (h.opposes e) e p hj hf,he.2.1,Nat.sub_zero]
  rw [r_w_wOppFace h (h.opposes e) e p hj hf,he.2.2.2.1,hr]

end PhaseTwo.ManuscriptTable
