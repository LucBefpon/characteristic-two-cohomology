import PhaseTwo.ManuscriptOrbitPairsFace

/-!
# The occurrence criterion and deletion of obstruction nodes

For a normalizer with the printed action, its anti-fixed characters
survive, hence the actual open index is a subset of the input index.
No positive obstruction node can remain, by persistence of the
corresponding exchanged pair and absence of open obstructions. The
dimension computation gives equality with the claimed smaller index.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span

universe v
variable {I J : Finset F.P} {x : Null G} {red : G.Reductive}
    {u : F.P ≃ₗ[ℤ] F.P}

theorem deleted_face (h : d.RootSupport) (hj : OppositionStable d J)
    (hf : ∀ a ∈ J, wOppFace h hj a = a)
    (hn : F.Implements n (wOppFace h hj).toLinearMap)
    (hc : IsConj (expPoint red x).val n) :
    let L := J \ OmegaPos d (wOppFace h hj)
    FaceConclusion.{v} red d L (lieAct red x) (lieU red x) ∧
    FaceConclusion.{v} red d L (groupAction red x) (groupU red x) := by
  intro L
  let w := wOppFace h hj
  obtain ⟨_,hd,e,⟨p⟩⟩ := reductive_root_hypotheses d red
  have o := h.opposes e
  have ha := antiFixed_wOppFace h o e p hj hf
  obtain ⟨I,⟨hi,hx,hg⟩,_⟩ := paired_face.{v} red d x
  have hsub := open_subset hi hx hj ha hc hn
  obtain ⟨m,hm,hm',ho,u,hu,_⟩ :=
    exists_open_normalizer red d (expPoint red x).val (expPoint red x).property
  have hΩ := open_omega_empty red d ((invol_iff _).mpr hm') hu ho
  have hle : antiFixed w ≤ antiFixed u := by
    rw [show antiFixed w = _ from ha,CReview.anti_eq_faceLattice hi hx hm ho hu]
    exact fun _ hb => ⟨hb.1,fun a ha => hb.2 a (hsub ha)⟩
  have hs : I ⊆ L := by
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨hsub ha,fun hb => ?_⟩
    have hr := (mem_simpleRoots.mp (hi.1 ha)).1
    have hf' := (CReview.fixed_iff_subsystem hi hx hm ho hu hr).mpr
      (mem_subsystem.mpr ⟨hr,AddSubmonoid.subset_closure ha⟩)
    have hm' := omega_persists (wOppFace_involutive h o p hj) hle (mem_OmegaPos.mp hb).1 hf'
    rw [hΩ] at hm'
    exact Finset.notMem_empty _ hm'
  have ht : FaceData.face d L ≤ FaceData.face d I :=
    fun _ hb => ⟨hb.1,fun a ha => hb.2 a (hs ha)⟩
  obtain ⟨_,hl,he⟩ := cor_pairs_face_criterion h hd o e p hj hf
  have hn' := (invol_iff _).mpr (conjugate_inv ((invol_iff _).mp (expPoint red x).property) hc)
  have hD := (dimension_of_pair red d hn hn' x hc).1
  rw [hx.dimension,← he] at hD
  have he' : D_J d I = D_J d L := by exact_mod_cast hD
  have hface : FaceData.face d L = FaceData.face d I := by
    by_contra hne
    have hh : D_J d L + 2 ≤ D_J d I := boundary_codim_ge_two red hi hl (lt_of_le_of_ne ht hne)
    omega
  have hI : L = I := face_unique_of_opp h hd o hl hi (fun _ => by rw [hface])
  rw [hI]
  exact ⟨hx,hg⟩

theorem occurrence_forces (h : d.RootSupport) (hj : OppositionStable d J)
    (hx : FaceConclusion.{v} red d J (lieAct red x) (lieU red x)) :
    (∀ a ∈ J, wOppFace h hj a = a) ∧ Omega d (wOppFace h hj) = ∅ := by
  obtain ⟨n,hc,hi,ho,w,hn,_⟩ :=
    exists_open_normalizer red d (expPoint red x).val (expPoint red x).property
  have he : w = wOppFace h hj := LinearEquiv.ext (CReview.open_action h hj hx hc ho hn)
  rw [← he]
  refine ⟨?_,open_omega_empty red d ((invol_iff _).mpr hi) hn ho⟩
  intro a ha
  have hr := (mem_simpleRoots.mp (hj.1 ha)).1
  exact (CReview.fixed_iff_subsystem hj hx hc ho hn hr).mpr
    (mem_subsystem.mpr ⟨hr,AddSubmonoid.subset_closure ha⟩)

theorem deleted_cascade (red : G.Reductive) (h : d.RootSupport) (hj : OppositionStable d J)
    (hf : ∀ a ∈ J, wOppFace h hj a = a)
    (hn : F.Implements n (wOppFace h hj).toLinearMap) (hi : n^2 = 1) :
    let L := moving_group F n
    let S := J \ OmegaPos d (wOppFace h hj)
    FaceConclusion.{v} red d S (groupAction red (psiPoint red ⟨n,hi⟩))
      (groupU red (psiPoint red ⟨n,hi⟩)) ∧
    ∃ redL : (Hull.scheme L).Reductive, IsLevi (Hull.incl L) ∧
    ∃ (FL : (Hull.scheme L).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
      RootPosition d (Hull.incl L) dL e (wOppFace h hj) ∧
      ∀ r : dL.CascadeParameters,
        let x := lieImage (Hull.incl L) ⟨r.X,(r.manuscript redL).2.1⟩
        FaceConclusion.{v} red d S (lieAct red x) (lieU red x) := by
  intro L S
  obtain ⟨redL,hι,_,_,FL,dL,e,hp,_⟩ := moving_data red d hn ((invol_iff _).mp hi)
  refine ⟨(deleted_face h hj hf hn (red := red) (x := psiPoint red ⟨n,hi⟩)
    (by rw [expPoint_psiPoint])).2,redL,hι,FL,dL,e,hp,?_⟩
  intro r x
  obtain ⟨b,_,hb⟩ := match_levi red redL hι hp hn hi r
  have hx : tr x b = psiPoint red ⟨n,hi⟩ := Subtype.ext hb
  apply (deleted_face h hj hf hn (red := red) (x := x) _).1
  refine isConj_iff.mpr ⟨b,(expPoint_equivariant red b x).symm.trans ?_⟩
  change (expPoint red (tr x b)).val = n
  rw [hx,expPoint_psiPoint]

/-- A face occurs on one side precisely when it occurs on both. The
criterion uses the actual quotient actions, with all fields of
FaceConclusion, and realizes the two sides on the same paired orbit. -/
theorem cor_pairs (red : G.Reductive) (h : d.RootSupport) (hj : OppositionStable d J) :
    let w := wOppFace h hj
    let P := (∀ a ∈ J, w a = a) ∧ Omega d w = ∅
    let L := fun x => FaceConclusion.{v} red d J (lieAct red x) (lieU red x)
    let H := fun x => FaceConclusion.{v} red d J (groupAction red x) (groupU red x)
    ((∃ x, L x) ↔ P) ∧ ((∃ x, H x) ↔ P) ∧ (P → ∃ x, L x ∧ H x) := by
  intro w P L H
  obtain ⟨_,hd,e,⟨p⟩⟩ := reductive_root_hypotheses d red
  have both : P → ∃ x, L x ∧ H x := by
    rintro ⟨hf,hΩ⟩
    obtain ⟨n,hn,hi⟩ := involutive_lift red d (wOppFace_involutive h (h.opposes e) p hj)
      (d.reflections_normalize (wOppFace_mem_reflections h e hj))
    let x := psiPoint red ⟨n,hi⟩
    have hc : IsConj (expPoint red x).val n := by rw [show expPoint red x = ⟨n,hi⟩ from
      expPoint_psiPoint red _]
    have ht := deleted_face.{v} h hj hf hn hc
    have he : J \ OmegaPos d (wOppFace h hj) = J := by
      rw [OmegaPos,show Omega d (wOppFace h hj) = ∅ from hΩ,Finset.empty_inter,Finset.sdiff_empty]
    rw [he] at ht
    exact ⟨x,ht⟩
  refine ⟨⟨?_,fun hp => (both hp).imp fun _ hr => hr.1⟩,
    ⟨?_,fun hp => (both hp).imp fun _ hr => hr.2⟩,both⟩
  · rintro ⟨x,hx⟩
    exact occurrence_forces h hj hx
  rintro ⟨x,hx⟩
  obtain ⟨I,⟨hi,hl,hg⟩,_⟩ := paired_face.{v} red d x
  obtain ⟨f⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  have he := face_unique_of_opp h hd (h.opposes e) hi hj
    (fun i => (hg.survives f i).symm.trans (hx.survives f i))
  rw [he] at hl
  exact occurrence_forces h hj hl

end PhaseTwo.ManuscriptOrbit
