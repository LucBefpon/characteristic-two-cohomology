import PhaseTwo.RepCommon
import PhaseTwo.RepExchanged
import PhaseTwo.DefectGoodRetraction

/-!
# Second jets kill functions on the reduced homogeneous space

The square of each right invariant descends to the involution
orbit. A commutator velocity whose restricted square vanishes
therefore kills every right invariant.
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

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}
open _root_.PhaseTwo.DefectGood
open CharTwo.Local.Jet

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem commutator_lift (s : G.Smooth) {n : G.Point K} (hn : n ^ 2 = 1) (u : G.lie)
    (h : G.rsq (diffOp n u) = 0) :
    ∃ g : G.Point (CoeffRing K), term G 1 g.eval.toLinearMap = (diffOp n u).val ∧
      g * base (CoeffRing K) n * g⁻¹ = base (CoeffRing K) n := by
  obtain ⟨k,hk0,hk1⟩ := tangent_jet G s u
  let g := commJet k n
  have hg0 : term G 0 g.eval.toLinearMap = 1 := commJet_term0 hn hk0
  have hg1 : term G 1 g.eval.toLinearMap = (diffOp n u).val := commJet_term1 hn hk0 hk1
  have hbn : (base (CoeffRing K) n)⁻¹ = base (CoeffRing K) n := by
    rw [← base_inv,inv_eq_of_mul_eq_one_right (show n * n = 1 by rwa [← sq])]
  have hbn2 : base (CoeffRing K) n * base (CoeffRing K) n = 1 := by
    nth_rw 1 [← hbn]
    exact inv_mul_cancel _
  have hinv : base (CoeffRing K) n * g⁻¹ * base (CoeffRing K) n = g := by
    unfold g commJet
    rw [mul_inv_rev,mul_inv_rev,mul_inv_rev,inv_inv,hbn]
    simp only [mul_assoc,← mul_assoc (base (CoeffRing K) n) (base (CoeffRing K) n),hbn2,one_mul]
  refine ⟨g,hg1,mul_right_cancel (b := base (CoeffRing K) n) ?_⟩
  rw [mul_assoc g,mul_assoc g,hinv,hbn2]
  exact jet_square hg0 hg1 h

theorem field_diff_zero (red : G.Reductive) (x : Null G) {a : A}
    (ha : RightFixed (expPoint red x).val a) (u : G.lie)
    (h : G.rsq (diffOp (expPoint red x).val u) = 0) :
    Cartier.field G (diffOp (expPoint red x).val u) a = 0 := by
  let y := expPoint red x
  let Y := G.involutionAction red.smooth
  let e := involutionEval y.val y.property
  obtain ⟨b,_,hb⟩ := group_full red x (cone_full red x) a
    ((involution_invariant red.smooth y.property a).mpr ha)
  obtain ⟨g,hg,hc⟩ := commutator_lift red.smooth y.property u h
  have hs : g ∈ (Y.schemeStabilizer e).points (CoeffRing K) :=
    (involution_stabilizer_test y.val y.property red.smooth g).mpr hc
  have he : g.eval.comp (Y.orbitAt e) = (Algebra.ofId K (CoeffRing K)).comp e := by
    rw [AlgebraAction.orbitAt_comp]
    exact hs
  have sep := G.separating_of_smooth red.smooth
  apply sep
  intro z
  rw [← G.regular_apply,Cartier.value sep,map_zero,← hg,term_apply]
  change CharTwo.Local.Jet.component 1 (g.eval (G.regularL z⁻¹ a)) = 0
  let c := Y.act z⁻¹ b
  apply jet_square_component _ (e c)
  rw [← map_pow,regularL_apply,← map_pow,← hb,← regularL_apply,← orbitAt_act]
  exact DFunLike.congr_fun he c

theorem exchanged_square_zero (s : G.Smooth) {p : d.RootGroups}
    (hs : p.RootSpaces) (hd : d.NoDouble) {w : F.P ≃ₗ[ℤ] F.P}
    (hw : WeylInvolution d w) {n : G.Point K} (hn : F.Implements n w.toLinearMap)
    (hi : n ^ 2 = 1) (ho : Omega d w = ∅)
    {a : F.P} (ha : a ∈ d.signedRoots) (hm : w a ≠ -a) :
    G.rsq (diffOp n (rootVec p a)) = 0 := by
  obtain ⟨c,_,he,_⟩ := obsMap_exchanged_root s hs hw hn hi ha
  rw [he]
  suffices h : G.model.ad (rootVec p a) (rootVec p (w a)) = 0 by rw [h,smul_zero]
  by_contra hne
  have hz : a + w a ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h))
  have hsum : a + w a ∈ d.signedRoots := (d.mem_signedRoots _).mpr
    (hs.support _ hz _ hne (ad_weight (rootVec_weight hs.support.signed p ha)
      (rootVec_weight hs.support.signed p (hw.signed_mem ha))))
  have hfix : a + w a ∈ fixedRoots d w := by
    refine Finset.mem_filter.mpr ⟨hsum,?_⟩
    rw [map_add,hw.involutive a,add_comm]
  have hmem := (mem_Omega_iff_ad_ne_zero hs hd hw hfix).mpr ⟨a,ha,rfl,hne⟩
  rw [ho] at hmem
  exact Finset.notMem_empty _ hmem


end PhaseTwo.Rep
