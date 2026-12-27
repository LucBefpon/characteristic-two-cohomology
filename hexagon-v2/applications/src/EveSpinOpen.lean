import EveSpinSigns
import PhaseTwo.ManuscriptOrbitPairsOccurrence
import PhaseTwo.ManuscriptOrbitOpen
import PhaseTwo.RepOpenLabel

/-! Openness on this flag. The fixed-simple calculation parallels the chamber
argument of ManuscriptTableCChamber, but there is no conjugation of the label.
The occurrence and open representative theorems are used on their actual faces. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.Rigidity
variable {w : J.P ≃ₗ[ℤ] J.P} {g : G.Point K}

private def fixedSimple (d : J.Data) (w : J.P ≃ₗ[ℤ] J.P) :=
  (simpleRoots d.roots).filter (fun b => w b = b)

omit [CharP K 2] in
private theorem fixed_roots [Infinite K] (h : d.RootSupport)
    (hs : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) {a : J.P} (ha : a ∈ d.roots) :
    w a = a ↔ a ∈ subsystem d (fixedSimple d w) := by
  let S := AddSubmonoid.closure (fixedSimple d w : Set J.P)
  have fixed (b) (hb : b ∈ S) : w b = b := by
    induction hb using AddSubmonoid.closure_induction with
    | mem x hx => exact (Finset.mem_filter.mp hx).2
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy]
  refine ⟨fun he => mem_subsystem.mpr ⟨ha,?_⟩,fun hb => fixed _ (mem_subsystem.mp hb).2⟩
  have aux : a ∈ S ∨ d.height (w a) < d.height a := by
    refine root_induction h.positive (fun b => b ∈ S ∨ d.height (w b) < d.height b)
      (.inl S.zero_mem) ?_ ?_ _ ha
    · rintro b c (hb|hb) (hc|hc)
      · exact .inl (S.add_mem hb hc)
      · exact .inr (by rw [map_add,fixed b hb,d.height_add,d.height_add]; omega)
      · exact .inr (by rw [map_add,fixed c hc,d.height_add,d.height_add]; omega)
      exact .inr (by rw [map_add,d.height_add,d.height_add]; omega)
    intro b hb
    have hr := (mem_simpleRoots.mp hb).1
    rcases hs b hr with eq|neg
    · exact .inl (AddSubmonoid.subset_closure (Finset.mem_filter.mpr ⟨hb,eq⟩))
    have hl := h.positive _ neg
    rw [height,neg_pair] at hl
    exact .inr (lt_trans (neg_pos.mp hl) (h.positive _ hr))
  exact aux.resolve_right (by rw [he]; exact lt_irrefl _)

variable [IsAlgClosed K] [Algebra.FiniteType K A]

private theorem same_face (red : G.Reductive) (hw : J.Implements g w.toLinearMap)
    (hs : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) :
    ∃ hj : OppositionStable d (fixedSimple d w), w = wOppFace (d.index_geometry red).1 hj := by
  obtain ⟨h,_,ex,⟨p⟩⟩ := reductive_root_hypotheses d red
  let I := fixedSimple d w
  have hI : I ⊆ simpleRoots d.roots := Finset.filter_subset _ _
  have inner {a : J.P} (ha : a ∈ subsystem d I) :
      -w (w_J h hI a) = -w_J h hI a := by
    have hb := w_J_neg_subsystem h hI ha
    rw [← map_neg]
    exact (fixed_roots h hs (subsystem_subset d _ hb)).mpr hb
  have hl : J.Longest ((w_J h hI).trans w) := by
    refine (d.longest_iff_signs red _).mpr
      ⟨J.normalizerMaps.mul_mem ⟨_,hw⟩ (w_J_normalizes h hI),fun a ha => ?_⟩
    rw [LinearEquiv.trans_apply]
    by_cases hin : a ∈ subsystem d I
    · rw [inner hin]
      exact subsystem_subset d _ (w_J_neg_subsystem h hI hin)
    obtain ⟨hr,hout⟩ := Finset.mem_sdiff.mp
      (w_J_perm_outside h hI (Finset.mem_sdiff.mpr ⟨ha,hin⟩))
    exact (hs _ hr).resolve_left (fun e => hout ((fixed_roots h hs hr).mp e))
  have wh := Longest.unique red hl d.longest
  have stable : OppositionStable d I := by
    refine ⟨hI,fun a ha => Finset.mem_filter.mpr
      ⟨(simpleRoots_opp_stable (h.opposes ex) p.involutive).2 _ (hI ha),?_⟩⟩
    have hin : a ∈ subsystem d I := mem_subsystem.mpr
      ⟨(mem_simpleRoots.mp (hI ha)).1,AddSubmonoid.subset_closure ha⟩
    rw [← wh,LinearEquiv.trans_apply,inner hin,map_neg]
    exact inner hin
  refine ⟨stable,LinearEquiv.ext fun a => ?_⟩
  have eq := DFunLike.congr_fun wh (w_J h hI a)
  rw [LinearEquiv.trans_apply,w_J_involutive] at eq
  exact eq

theorem open_of_signs (red : G.Reductive) (hw : J.Implements g w.toLinearMap)
    (hi : g⁻¹ = g) (ho : Omega d w = ∅)
    (hs : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) : OpenAt J g := by
  obtain ⟨hj,he⟩ := same_face red hw hs
  have hf : ∀ a ∈ fixedSimple d w, w a = a := fun _ ha => (Finset.mem_filter.mp ha).2
  have h := (cor_pairs.{0} red (d.index_geometry red).1 hj).2.2
  obtain ⟨x,hx,-⟩ := h (by rw [← he]; exact ⟨hf,ho⟩)
  obtain ⟨_,_,_,_,_,hall⟩ := proposition8_5.{0} hj hx
  rw [he] at hw
  exact (hall g hw ((invol_iff g).mpr hi)).1.isOpen

variable {u : Fin n → J.P}

theorem Slots.open_iff (h : Slots π J.T o u) (red : G.Reductive) (hp : CentralIsogeny π)
    (h₂ : Axes u) (hs : Prefix u r w) (hw : J.Implements g w.toLinearMap)
    (hi : g⁻¹ = g) (d : J.Data) :
    OpenAt J g ↔ ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots :=
  ⟨fun hg => (open_label red d ((invol_iff g).mpr hi) hw (open_cell_self hg)).2.2,
    open_of_signs red hw hi (h.omega_empty red hp h₂ hs d)⟩

theorem Slots.open_at (h : Slots π J.T o u) (red : G.Reductive) (hp : CentralIsogeny π)
    (h₂ : Axes u) (hb : Based alt d u) (hs : Prefix u r w)
    (hw : J.Implements g w.toLinearMap) (hi : g⁻¹ = g) : OpenAt J g :=
  (h.open_iff red hp h₂ hs hw hi d).mpr (hb.signs hs)

#print axioms open_of_signs
#print axioms Slots.open_iff
#print axioms Slots.open_at
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
