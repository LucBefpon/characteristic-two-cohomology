import PhaseTwo.ManuscriptTableCRoots
import PhaseTwo.ManuscriptTableGeneral

/-! # The involution attached to the middle node of C₃ -/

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
    (red : G.Reductive) (t : HasType d (typeC 3))

include red t

theorem simple_neg (i : Fin 3) : d.w₀ (t.simple i) = -t.simple i := t.w₀_simple red i

theorem root_neg (x : Fin 3 → ℤ) : d.w₀ (t.rootMap x) = -t.rootMap x := by
  change d.w₀ (∑ i, x i • t.simple i) = -∑ i, x i • t.simple i
  simp only [map_sum, map_smul, simple_neg red t, smul_neg, Finset.sum_neg_distrib]

theorem stable : OppositionStable d {t.simple 1} :=
  ⟨Finset.singleton_subset_iff.mpr (t.simple_mem_simpleRoots 1), fun a ha => by
    rw [Finset.mem_singleton.mp ha, simple_neg red t, neg_neg]
    exact Finset.mem_singleton_self _⟩

def action : F.P ≃ₗ[ℤ] F.P := wOppFace (d.index_geometry red).1 (stable red t)

theorem is_weyl : WeylInvolution d (action red t) := by
  obtain ⟨h,_,e,⟨p⟩⟩ := reductive_root_hypotheses d red
  exact wOppFace_weylInvolution h (h.opposes e) e p (stable red t)

theorem middle_reflection (a : F.P) :
    action red t a = d.w₀ (d.rootReflection (t.simple 1) a) := by
  have h := (d.index_geometry red).1
  have hj := stable red t
  have hc := faceCascade_cascade h hj.1
  rw [ManuscriptTable.sub_single (d.parity red).reduced (t.simple_mem_simpleRoots 1)] at hc
  have hne : (faceCascade h hj.1).Nonempty := by
    generalize faceCascade h hj.1 = c at hc ⊢
    have hm := Finset.singleton_nonempty (t.simple 1)
    generalize ({t.simple 1} : Finset F.P) = S at hc hm
    cases hc with
    | empty => exact (Finset.not_nonempty_empty hm).elim
    | step _ _ => exact ⟨_, Finset.mem_insert_self _ _⟩
  obtain ⟨b,hb⟩ := hne
  have he : faceCascade h hj.1 = {t.simple 1} := by
    have hba := Finset.mem_singleton.mp (hc.subset hb)
    exact Finset.Subset.antisymm hc.subset (Finset.singleton_subset_iff.mpr (hba ▸ hb))
  change wOppFace h hj a = _
  rw [wOppFace_apply, w_J_apply, he, Data.reflectSum, Finset.sum_singleton, reflection_apply]

theorem act_root (x : Fin 3 → ℤ) :
    action red t (t.rootMap x) = -t.rootMap (reflect x) := by
  rw [middle_reflection, t.rootReflection_rootMap, root_neg red t]
  rfl

theorem fixes : ∀ a ∈ ({t.simple 1} : Finset F.P), action red t a = a := by
  intro a ha
  rw [Finset.mem_singleton.mp ha, middle_reflection, reflection_neg _ _ (t.simple_mem_roots 1),
    map_neg, simple_neg red t, neg_neg]

theorem opp_single {a : F.P} (ha : a ∈ simpleRoots d.roots) : oppOrbit d a = {a} := by
  obtain ⟨i,hi⟩ := t.simpleEquiv.surjective ⟨a,ha⟩
  have hi' : t.simple i = a := congrArg Subtype.val hi
  rw [← hi', oppOrbit, simple_neg red t, neg_neg, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]

theorem counts : p_w d (action red t) = 8 ∧ r_w (action red t) = 2 := by
  obtain ⟨h,hd,e,⟨p⟩⟩ := reductive_root_hypotheses d red
  have hj := stable red t
  have hf := fixes red t
  unfold action
  constructor
  · rw [p_w_wOppFace h (h.opposes e) e p hj hf, t.N_eq red, count, N_J,
      ManuscriptTable.sub_single hd (t.simple_mem_simpleRoots 1), Finset.card_singleton]
  have hc : (simpleRoots d.roots).card = 3 := by
    simpa using (Fintype.card_congr t.simpleEquiv).symm
  have hi : Set.InjOn (oppOrbit d) ↑(simpleRoots d.roots \ {t.simple 1}) := by
    intro a ha b hb he
    rw [opp_single red t (Finset.mem_sdiff.mp ha).1, opp_single red t (Finset.mem_sdiff.mp hb).1,
      Finset.singleton_inj] at he
    exact he
  rw [r_w_wOppFace h (h.opposes e) e p hj hf, r_J, oppOrbits, Finset.card_image_of_injOn hi,
    Finset.card_sdiff_of_subset hj.1, hc, Finset.card_singleton]

end
end PhaseTwo.ManuscriptTableC
