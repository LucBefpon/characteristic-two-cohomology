import PhaseTwo.CReviewAction
import PhaseTwo.RepPairing
import PhaseTwo.RepFixedTorus
import PhaseTwo.RepCFaceDetection
import CharTwo.CoverStabilizer
import PhaseTwo.ChartFixed

/-!
# Toral directions of the reduced centralizer

A nonvanishing highest section has a square root on the group after
pullback along the orbit map. Its restriction to the torus recovers
the undoubled character, so its differential detects the toral
directions even at a nonsmooth scheme stabilizer.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.AffineGroup.AlgebraAction CharTwo.Highest
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {v : G.lie}

theorem dchar_of_root (red : G.Reductive) (x : Null G) {i : F.P}
    (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (hd : d.Dominant i) (hw : w i = -i) (ht : v ∈ subgroupLie F.T.τ.range)
    (hc : v ∈ subgroupLie (Subgroup.centralizer ({(expPoint red x).val} : Set (G.Point K)))) :
    F.T.dChar i v = 0 := by
  obtain ⟨b,hb,hv⟩ := detected_line red x hd hn ((invol_iff _).mp (expPoint red x).property) hw
  let X := G.coneAction red.smooth
  let y := coneEval x.val x.property
  obtain ⟨a,ha,he⟩ := X.orbitAt_root y red.smooth (G.evalH_invariant red.smooth b.val.val)
  have hε : G.ε a ^ 2 = y (G.evalH b.val.val) := by rw [← map_pow,he,X.orbit_counit]
  have hne : G.ε a ≠ 0 := fun h => hv (hε.symm.trans (by rw [h,sq,zero_mul]))
  have hval (t : TorusPoints K F.rank) :
      (F.T.τ t).eval a = (character (-i) t : K) * G.ε a := by
    have hu := (d.eig_iff G.cupAction.rep).mp
      ((mem_cupUntwist_weight red.smooth d i b.val).mp hb) t⁻¹
    rw [G.cupAction.act_rep,character_add,Units.val_mul,character_inv] at hu
    apply frobenius_inj K 2
    change (F.T.τ t).eval a ^ 2 = ((character (-i) t : K) * G.ε a)^2
    rw [← map_pow,he,orbitAt_eval,← map_inv,Equivariant.on_act (G.evalH_rational red.smooth),
      hu,map_smul,map_smul,smul_eq_mul,mul_pow,hε,character_neg,sq]
  have hz : v.val.lin a = 0 := by
    have h₁ : v.val.lin (a - algebraMap K A (G.ε a)) = 0 := by
      apply hc
      intro g hg
      have hg' : g ∈ X.stabilizer y := by
        change g ∈ (G.coneAction red.smooth).stabilizer (coneEval x.val x.property)
        rw [mem_cone_stabilizer_iff,← stabilizer_expPoint_eq red x,mul_inv_eq_iff_eq_mul]
        exact (Subgroup.mem_centralizer_singleton_iff.mp hg).eq
      have h : (1 : G.Point K).eval (G.rightPull g a) = (1*g).eval a := G.regular_right a g 1
      rw [ha g hg',one_mul,Point.one_eval,Algebra.algebraMap_self_apply] at h
      rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,← h,sub_self]
    rwa [map_sub,Algebra.algebraMap_eq_smul_one,map_smul,show v.val.lin 1 = 0 from ((AffineGroup.mem_lie _).mp v.property).one,
      smul_zero,sub_zero] at h₁
  have h₁ : F.T.dChar (-i) v = 0 := by
    rw [F.T.dChar_eq ht _ (z := (G.ε a)⁻¹ • a) ?_,map_smul,hz,smul_zero]
    intro t
    rw [map_smul,hval,smul_eq_mul,mul_comm _ (G.ε a),← mul_assoc,inv_mul_cancel₀ hne,one_mul]
  rwa [F.T.dChar_neg ht,neg_eq_zero] at h₁

omit [Algebra.FiniteType K A] in
theorem fixed_directions (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    (ht : v ∈ subgroupLie F.T.τ.range) (hv : ∀ a, w a = -a → F.T.dChar a v = 0) :
    v ∈ subgroupLie (fixed_torus F n) := by
  obtain ⟨s,π,hs,hker,he⟩ := fixed_quotient hn (action_involutive hn hi)
  rw [← he]
  let S := subtorus F.T hs
  choose j hj using fun z => hs z
  let χ := F.T.differentialAt v ht
  have h₁ (b c : F.P) (hbc : π b = π c) : χ b = χ c := by
    rw [← sub_eq_zero,← map_sub]
    exact hv _ ((hker _).mp (by rw [map_sub,hbc,sub_self]))
  let f : CharTwo.Lattice s →+ K :=
    { toFun z := χ (j z)
      map_zero' := by rw [h₁ (j 0) 0 (by rw [hj,map_zero]),map_zero]
      map_add' x y := by rw [h₁ (j (x+y)) (j x+j y) (by rw [hj,map_add,hj,hj]),map_add] }
  obtain ⟨z,hz,hf⟩ := S.realizes_tangent f
  have hz' : z ∈ subgroupLie F.T.τ.range := by
    suffices S.τ.range ≤ F.T.τ.range from Hull.lie_le this hz
    rintro _ ⟨b,rfl⟩
    rw [show S = subtorus F.T hs from rfl,subtorus_at]
    exact ⟨_,rfl⟩
  have he' : v = z := by
    apply sub_eq_zero.mp
    apply F.T.dChar_detect (Submodule.sub_mem _ ht hz')
    intro b
    have hc : S.dChar (π b) z = F.T.dChar b z := by
      apply S.dChar_eq hz (z := F.T.charLift b)
      intro y
      rw [show S = subtorus F.T hs from rfl,subtorus_at,F.T.charLift_eval,character_pull]
    rw [map_sub,← hc,hf,sub_eq_zero]
    exact h₁ b (j (π b)) (hj _).symm
  rwa [he']

theorem toral_intersection (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n) :
    subgroupLie F.T.τ.range ⊓ subgroupLie (Subgroup.centralizer ({n} : Set (G.Point K))) ≤
      subgroupLie (fixed_torus F n) := by
  rintro v ⟨ht,hc⟩
  let x := psiPoint red ⟨n,hi⟩
  have hex : (expPoint red x).val = n := by rw [show x = _ from rfl,expPoint_psiPoint]
  obtain ⟨J,⟨hj,hx,_⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨r,hd,e,_⟩ := reductive_root_hypotheses d red
  have he := CReview.anti_eq_faceLattice hj hx (hex ▸ IsConj.refl n) ho hn
  have hf (a : F.P) (ha : a ∈ face d J) : F.T.dChar a v = 0 := by
    have h₁ := face_subset_faceLattice d J ha
    rw [← he,mem_antiFixed] at h₁
    exact dchar_of_root red x (by rw [hex]; exact hn)
      (mem_face_iff_faceLattice_dominant.mp ha).2 h₁ ht (by rw [hex]; exact hc)
  apply fixed_directions hn ((invol_iff _).mp hi) ht
  intro a ha
  have ha' : a ∈ faceLattice d J := by rwa [← he,mem_antiFixed]
  obtain ⟨i,j,hi',hj',rfl⟩ := span_face_eq_faceLattice r hd (r.opposes e) hj ha'
  rw [sub_eq_add_neg,F.T.dChar_add ht,F.T.dChar_neg ht,hf _ hi',hf _ hj',neg_zero,add_zero]

end PhaseTwo.ManuscriptOrbit
