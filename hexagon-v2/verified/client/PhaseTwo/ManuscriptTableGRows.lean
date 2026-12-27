import PhaseTwo.ManuscriptTableGFaces
import PhaseTwo.ManuscriptTableSpRow

/-!
# The three G₂ entries after Corollary 9.3

Each entry keeps the initial set of fixed simple roots, the surviving
face after the obstruction test, the numerical invariants and the
additive generators. `Row` supplies the actual group and Lie assertions.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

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
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

universe v

structure Entry (red : G.Reductive) (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P)
    (J L : Finset F.P) (P R B C M D : ℕ) (S : Set F.P) : Prop where
  label : ∃ h : d.RootSupport, ∃ hj : OppositionStable d J,
    w = wOppFace h hj ∧ ∀ b ∈ J, w b = b
  surviving : J \ OmegaPos d w = L
  moving : p_w d w = P
  rankInt : r_w w = R
  rankMod : a_w w = B
  obstructions : (Omega d w).card = C
  generators : FaceData.face d L = AddSubmonoid.closure S
  orbits : Row.{v} red d w L M D

theorem long_row (red : G.Reductive) (sc : SimplyConnected ht) :
    ∃ w : F.P ≃ₗ[ℤ] F.P, (∀ i, w i = d.rootReflection (rt ht 3 2) i) ∧
      Omega d w = ∅ ∧ Entry.{v} red d w {ht.simple 0} {ht.simple 0}
        5 1 1 0 6 6 {sc.omega 1} := by
  obtain ⟨h,_⟩ := reductive_root_hypotheses d red
  obtain ⟨hN,hr,_⟩ := typeG2_invariants red ht sc
  obtain ⟨hj,hw,hf,hp,hR⟩ := single red h (negative ht red sc) hr
    (ht.simple_mem_simpleRoots 0)
  let w := wOppFace h hj
  have hl := long_label ht red sc hw
  have hΩ := long_omega ht red sc hl
  have hL : ({ht.simple 0} : Finset F.P) \ OmegaPos d w = {ht.simple 0} := by
    rw [OmegaPos,hΩ,Finset.empty_inter,Finset.sdiff_empty]
  have ha := rank ht sc 0 hw
  have hP : p_w d w = 5 := by rw [hp,hN]
  have hc : (Omega d w).card = 0 := Finset.card_eq_zero.mpr hΩ
  refine ⟨w,hl,hΩ,⟨h,hj,rfl,hf⟩,hL,hP,hR,ha,hc,face_long ht red sc,row red h hj hf hL ?_ ?_⟩
  · rw [hP,hR,hc]
  rw [hP,ha]

theorem short_row (red : G.Reductive) (sc : SimplyConnected ht) :
    ∃ w : F.P ≃ₗ[ℤ] F.P, (∀ i, w i = d.rootReflection (rt ht 2 1) i) ∧
      Omega d w = {ht.simple 1,-ht.simple 1} ∧ Entry.{v} red d w {ht.simple 1} ∅
        5 1 1 2 8 6 {sc.omega 0,sc.omega 1} := by
  obtain ⟨h,_⟩ := reductive_root_hypotheses d red
  obtain ⟨hN,hr,_⟩ := typeG2_invariants red ht sc
  obtain ⟨hj,hw,hf,hp,hR⟩ := single red h (negative ht red sc) hr
    (ht.simple_mem_simpleRoots 1)
  let w := wOppFace h hj
  have hl := short_label ht red sc hw
  have hΩ := short_omega ht red sc hl
  have hL : ({ht.simple 1} : Finset F.P) \ OmegaPos d w = ∅ := by
    refine Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr ?_)
    rw [mem_OmegaPos,hΩ]
    exact ⟨Finset.mem_insert_self _ _,ht.simple_mem_roots 1⟩
  have ha := rank ht sc 1 hw
  have hP : p_w d w = 5 := by rw [hp,hN]
  have hc : (Omega d w).card = 2 := by
    rw [hΩ]
    apply Finset.card_pair
    rw [long,neg,ne_eq,rt_eq]
    decide
  refine ⟨w,hl,hΩ,⟨h,hj,rfl,hf⟩,hL,hP,hR,ha,hc,face_all ht red sc,row red h hj hf hL ?_ ?_⟩
  · rw [hP,hR,hc]
  rw [hP,ha]

theorem longest_row (red : G.Reductive) (sc : SimplyConnected ht) :
    Omega d d.w₀ = ∅ ∧ Entry.{v} red d d.w₀ ∅ ∅
      6 2 0 0 8 6 {sc.omega 0,sc.omega 1} := by
  obtain ⟨h,_⟩ := reductive_root_hypotheses d red
  obtain ⟨hN,hr,_⟩ := typeG2_invariants red ht sc
  obtain ⟨hj,hw,hp,hR⟩ := empty red h (negative ht red sc) hr
  let w := wOppFace h hj
  have hw' : ∀ i, w i = -i := by rw [show w = d.w₀ from hw]; exact negative ht red sc
  have hf : ∀ b ∈ (∅ : Finset F.P), w b = b := by simp
  have hΩ := longest_omega (d := d) hw'
  have hL : (∅ : Finset F.P) \ OmegaPos d w = ∅ := Finset.empty_sdiff _
  have ha := rank_neg hw'
  have hP : p_w d w = 6 := hp.trans hN
  have hc : (Omega d w).card = 0 := Finset.card_eq_zero.mpr hΩ
  rw [← hw]
  refine ⟨hΩ,⟨h,hj,rfl,hf⟩,hL,hP,hR,ha,hc,face_all ht red sc,row red h hj hf hL ?_ ?_⟩
  · rw [hP,hR,hc]
  rw [hP,ha]

end PhaseTwo.ManuscriptTable.GTwo
