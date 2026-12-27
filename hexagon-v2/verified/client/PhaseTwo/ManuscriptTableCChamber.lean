import PhaseTwo.ManuscriptTableCAction
import PhaseTwo.ManuscriptOrbitModelsChamber

/-! # Conjugating a Weyl involution into the form of Corollary 9.3 -/

namespace PhaseTwo.ManuscriptTableC
noncomputable section
open CharTwo CharTwo.DegreeTable
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

open CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptOrbit
open scoped Classical
universe u
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    (red : G.Reductive)

open CharTwo.Extension.Rigidity

include red in
/-- A conjugate of the Weyl element fixes or reverses each positive root.
The choice is realized by a normalizer element in the given group. -/
private theorem orient (d : F.Data) (hw : WeylInvolution d w)
    (hn : F.Implements n w.toLinearMap) :
    ∃ (m : G.Point K) (v : F.P ≃ₗ[ℤ] F.P), F.Implements m v.toLinearMap ∧
      ∀ a ∈ d.roots, v.symm (w (v a)) = a ∨ -v.symm (w (v a)) ∈ d.roots := by
  obtain ⟨ν,hν,hs⟩ := Models.regular_signs red d hw
  have hr := (d.index_geometry red).1
  obtain ⟨m,_,v,hv,hmax⟩ := minimum_realized F (fun _ => True)
    (fun u => -Lattice.pair (u d.rootSum) ν)
    ⟨1,trivial,LinearEquiv.refl ℤ _,Implements.one⟩
  have hvroot (a : F.P) (ha : a ∈ d.roots) : v a ∈ d.signedRoots :=
    (d.mem_signedRoots _).mpr (moved_root hr ha hv)
  have hpos (a : F.P) (ha : a ∈ d.roots) : 0 < Lattice.pair (v a) ν := by
    obtain ⟨ha',u,hu,hu'⟩ := (d.signed_roots red _).mp (hvroot a ha)
    have hne := hν _ ha' u hu hu'
    by_contra! hneg
    have hm := mul_neg_of_pos_of_neg (sum_regular hr ha) (lt_of_le_of_ne hneg hne)
    obtain ⟨b,hb⟩ := d.reflection_normalizes a ha
    have hb' : F.Implements b (reflEquiv d a ha).toLinearMap := hb
    have hl := hmax _ trivial ((reflEquiv d a ha).trans v) (hv.mul hb')
    change -Lattice.pair (v d.rootSum) ν ≤
      -Lattice.pair (v (reflEquiv d a ha d.rootSum)) ν at hl
    rw [refl_apply,map_sub,map_smul,sub_pair,smul_pair] at hl
    omega
  refine ⟨m,v,hv,?_⟩
  intro a ha
  by_cases he : w (v a) = v a
  · exact Or.inl (by rw [he,v.symm_apply_apply])
  have hneg := hs _ (hvroot a ha) he (hpos _ ha)
  have hu : F.Implements (m⁻¹ * (n * m)) ((v.trans w).trans v.symm).toLinearMap :=
    hv.inv_equiv.mul (hn.mul hv)
  right
  refine (moved_root hr ha hu).resolve_left fun hp => ?_
  have hh := hpos _ hp
  rw [LinearEquiv.trans_apply,v.apply_symm_apply] at hh
  exact hneg.not_ge hh.le

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem fixed_subsystem (h : d.RootSupport)
    (hs : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    {a : F.P} (ha : a ∈ d.roots) :
    w a = a ↔ a ∈ subsystem d ((simpleRoots d.roots).filter (fun b => w b = b)) := by
  let J := (simpleRoots d.roots).filter (fun b => w b = b)
  constructor
  · intro he
    have ht : ∀ b ∈ d.roots, d.height (w b) ≤ d.height b ∧
        (d.height (w b) = d.height b → b ∈ AddSubmonoid.closure (J : Set F.P)) := by
      apply root_induction h.positive
      · rw [map_zero]
        exact ⟨le_rfl,fun _ => AddSubmonoid.zero_mem _⟩
      · rintro b c ⟨hb,hb'⟩ ⟨hc,hc'⟩
        rw [map_add,d.height_add,d.height_add]
        exact ⟨by omega,fun heq => AddSubmonoid.add_mem _ (hb' (by omega)) (hc' (by omega))⟩
      intro b hb
      have hr := (mem_simpleRoots.mp hb).1
      rcases hs b hr with hf|hf
      · rw [hf]
        exact ⟨le_rfl,fun _ => AddSubmonoid.subset_closure (Finset.mem_filter.mpr ⟨hb,hf⟩)⟩
      have hp := h.positive _ hr
      have hn := h.positive _ hf
      rw [height,neg_pair] at hn
      rw [height] at hp
      rw [height,height]
      exact ⟨by omega,fun e => False.elim (by omega)⟩
    exact mem_subsystem.mpr ⟨ha,(ht a ha).2 (by rw [he])⟩
  intro hm
  have hc := (mem_subsystem.mp hm).2
  clear hm ha
  induction hc using AddSubmonoid.closure_induction with
  | mem b hb => exact (Finset.mem_filter.mp hb).2
  | zero => exact map_zero _
  | add b c _ _ hb hc => rw [map_add,hb,hc]

include red in
private theorem chamber_form (hn : F.Implements n w.toLinearMap)
    (hs : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) :
    ∃ (J : Finset F.P) (hj : OppositionStable d J),
      w = wOppFace (d.index_geometry red).1 hj ∧ ∀ a ∈ J, w a = a := by
  obtain ⟨h,_,e,⟨p⟩⟩ := reductive_root_hypotheses d red
  let J := (simpleRoots d.roots).filter (fun b => w b = b)
  have hj : J ⊆ simpleRoots d.roots := Finset.filter_subset _ _
  have hf {a : F.P} (ha : a ∈ d.roots) : w a = a ↔ a ∈ subsystem d J :=
    fixed_subsystem h hs ha
  have hl : F.Longest ((w_J h hj).trans w) := by
    apply (d.longest_iff_signs red _).mpr
    refine ⟨F.normalizerMaps.mul_mem ⟨_,hn⟩ (w_J_normalizes h hj),?_⟩
    intro b hb
    rw [LinearEquiv.trans_apply]
    by_cases hm : b ∈ subsystem d J
    · have hb' := w_J_neg_subsystem h hj hm
      have hr := subsystem_subset d J hb'
      rw [← map_neg,(hf hr).mpr hb']
      exact hr
    have hm' := Finset.mem_sdiff.mp (w_J_perm_outside h hj (Finset.mem_sdiff.mpr ⟨hb,hm⟩))
    exact (hs _ hm'.1).resolve_left fun f => hm'.2 ((hf hm'.1).mp f)
  have hh := Longest.unique red hl d.longest
  have ho : OppositionStable d J := by
    refine ⟨hj,?_⟩
    intro b hb
    have hr := (mem_simpleRoots.mp (hj hb)).1
    have hm : b ∈ subsystem d J := (hf hr).mp (Finset.mem_filter.mp hb).2
    have hp := w_J_neg_subsystem h hj hm
    have he : -d.w₀ b = -w_J h hj b := by
      rw [← hh, LinearEquiv.trans_apply, ← map_neg, (hf (subsystem_subset d J hp)).mpr hp]
    refine Finset.mem_filter.mpr ⟨(simpleRoots_opp_stable (h.opposes e) p.involutive).2 _ (hj hb),?_⟩
    rw [he]
    exact (hf (subsystem_subset d J hp)).mpr hp
  refine ⟨J,ho,LinearEquiv.ext fun a => ?_,fun a ha => (Finset.mem_filter.mp ha).2⟩
  have he := DFunLike.congr_fun hh (w_J h hj a)
  rw [LinearEquiv.trans_apply,w_J_involutive] at he
  exact he

/-- The chamber assertion at the start of line 2619. The involution
belongs to the actual Weyl group through the normalizer condition. -/
theorem conjugate_form (red : G.Reductive) (d : F.Data) (hw : Function.Involutive w)
    (hm : w.toLinearMap ∈ F.normalizerMaps) :
    ∃ (m : G.Point K) (v : F.P ≃ₗ[ℤ] F.P), F.Implements m v.toLinearMap ∧
      ∃ (J : Finset F.P) (hj : OppositionStable d J),
        (v.trans w).trans v.symm = wOppFace (d.index_geometry red).1 hj ∧
        ∀ a ∈ J, wOppFace (d.index_geometry red).1 hj a = a := by
  obtain ⟨n,hn,hi⟩ := involutive_lift red d hw hm
  have hw' := weyl_of_normalizer red d hn ((invol_iff _).mp hi)
  obtain ⟨m,v,hv,hs⟩ := orient red d hw' hn
  have hu : F.Implements (m⁻¹ * (n * m)) ((v.trans w).trans v.symm).toLinearMap :=
    hv.inv_equiv.mul (hn.mul hv)
  obtain ⟨J,hj,he,hf⟩ := chamber_form red (d := d) hu hs
  exact ⟨m,v,hv,J,hj,he,by rw [← he]; exact hf⟩

end
end PhaseTwo.ManuscriptTableC
