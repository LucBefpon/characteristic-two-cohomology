import PhaseTwo.ManuscriptTableGClasses

/-! # The root representatives in the two G₂ reflection rows -/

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

open CharTwo.ExtensionA204.OrbitAndOrdinary

variable {b : F.P} {p : d.RootGroups}

theorem long_negated (red : G.Reductive) (sc : SimplyConnected ht)
    (hw : ∀ i, w i = d.rootReflection (rt ht 3 2) i)
    (hb : b ∈ d.roots) (he : w b = -b) : b = rt ht 3 2 := by
  obtain ⟨i,j,rfl⟩ := coordinates ht sc b
  rw [positive ht red] at hb
  rw [hw,long_action ht red,neg,rt_eq] at he
  rw [rt_eq]
  unfold Positive at hb
  omega

theorem short_negated (red : G.Reductive) (sc : SimplyConnected ht)
    (hw : ∀ i, w i = d.rootReflection (rt ht 2 1) i)
    (hb : b ∈ d.roots) (he : w b = -b) : b = rt ht 2 1 := by
  obtain ⟨i,j,rfl⟩ := coordinates ht sc b
  rw [positive ht red] at hb
  rw [hw,short_action ht red,neg,rt_eq] at he
  rw [rt_eq]
  unfold Positive at hb
  omega

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem single_cascade {C : Finset F.P} (hc : InvolutionCascade d w C)
    (hr : r_w w = 1) (hu : ∀ {a}, a ∈ d.roots → w a = -a → a = b) : C = {b} := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp ((cascade_card_eq_r_w hc).trans hr)
  have hm := hc.sub (show a ∈ C by rw [ha]; exact Finset.mem_singleton_self _)
  have he := hc.expand a
  rw [ha,Finset.sum_singleton,(d.reflection a hm).1,two_zsmul] at he
  have hv : w a = -a := by
    calc
      _ = a - (a - w a) := by abel
      _ = -a := by rw [he]; abel
  exact ha.trans (congrArg (fun x => ({x} : Finset F.P)) (hu hm hv))

theorem root_match (red : G.Reductive) (h : p.RootSpaces)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hr : r_w w = 1) (hu : ∀ {a}, a ∈ d.roots → w a = -a → a = b) :
    ∃ x : Null G, x.val = rootVec p (-b) ∧ IsConj (expPoint red x).val n := by
  obtain ⟨redL,hι,_,_,FL,dL,e,hp,_⟩ := moving_data red d hn ((invol_iff _).mp hi)
  obtain ⟨rank,_⟩ := root_structure K _ redL FL dL
  have hc := cascade_push hp
    (InvolutionCascade.of_w₀ rank.support.signed (dL.orbit_expansion redL).1)
  have hC := single_cascade hc hr hu
  obtain ⟨r⟩ := dL.cascadeParameters_exist redL
  obtain ⟨u,_,he⟩ := match_levi red redL hι hp hn hi r
  obtain ⟨s,hs⟩ := embedded_cascade redL hι.1 hp h r
  let x : Null G := ⟨cascadeSumVec p (levi_cascade dL e),
    cascadeSumVec_rsq_zero h (d.parity red).reduced hc⟩
  have hb := hc.sub (show b ∈ levi_cascade dL e by rw [hC];exact Finset.mem_singleton_self _)
  refine ⟨x,?_,(tr_iff red x n hi).mpr ⟨u*F.T.τ s,Subtype.ext ?_⟩⟩
  · change cascadeSumVec p (levi_cascade dL e) = _
    rw [cascadeSumVec,hC,Finset.sum_singleton,rootVec_neg_pos h.support.signed p hb]
  change localAd (u * F.T.τ s) (cascadeSumVec p (levi_cascade dL e)) = _
  rw [localAd_mul,← hs,he]

end PhaseTwo.ManuscriptTable.GTwo
