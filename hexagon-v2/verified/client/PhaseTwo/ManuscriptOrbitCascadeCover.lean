import PhaseTwo.ManuscriptOrbitBorelFactor

/-!
# The cover and the Borel factorization at the printed representatives

The Lie representative need not map to a torus normalizer under the
equivariant orbit bijection. Transport only the numerical rank, using
the conjugacy of its image with the prescribed representative.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Highest CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart
open Module

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A M : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing M] [Algebra K M] [Algebra.FiniteType K M]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K} {J : Finset F.P}
    {L : AffineGroup K M} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem move_identity {B : Type} [CommRing B] [Algebra K B]
    (X : G.AlgebraAction B) (p : B →ₐ[K] K) : move X p 1 = p := by
  apply AlgHom.ext
  intro a
  rw [move,AlgHom.comp_apply,orbitAt_eval,inv_one,act_one,AlgHom.id_apply]

theorem point_cover (red : G.Reductive) (d : F.Data) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (x : Null G)
    (hc : IsConj (expPoint red x).val n) (hx : OpenAt F (expPoint red x).val) :
    letI := Multiplicity.lie_finite red x
    letI := Multiplicity.group_finite red x
    ∃ D : ℕ, Cover red F D (f_w w) (G.coneAction red.smooth)
      (coneEval x.val x.property) (lieAct red x) (atRep x.property) ∧
      Cover red F D (f_w w) (G.involutionAction red.smooth) (atE red x)
        (groupAction red x) (groupPoint red x) := by
  let := Multiplicity.lie_finite red x
  let := Multiplicity.group_finite red x
  obtain ⟨J,⟨hj,hl,hg⟩,_⟩ := paired_face.{0} red d x
  have hw := (open_label red d hi hn (open_cell_self ho)).1
  obtain ⟨_,_,hd⟩ := CReview.counts hj hl hc ho hn
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have rg : finrank K ((G.involutionAction red.smooth).orbitDifferential
      (atE red x)).range + f_w w = D_J d J := by
    rw [atE,involution_rank_conjugate red.smooth _ hi hc,
      involution_orbitDifferential_rank red.smooth rank hw.involutive hw.signed_mem hn hi,
      Nat.add_assoc,f_w_add_a_w w hw.involutive,hd]
  have rl : finrank K ((G.coneAction red.smooth).orbitDifferential
      (coneEval x.val x.property)).range + f_w w = D_J d J := by
    rw [← orbit_differential_rank red x]
    exact rg
  have htr : tr x 1 = x := Subtype.ext (localAd_one x.val)
  obtain ⟨bl,bg⟩ := paired_detects red x 1 (F := F) (by rwa [htr])
  rw [move_identity] at bl bg
  have fl := cone_full red x
  exact ⟨D_J d J,
    cover_of_model red (cone_model red.smooth x.property) fl bl hl.ring.dimension hl.ring.strong rl,
    cover_of_model red (group_model red x) (group_full red x fl) bg
      hg.ring.dimension hg.ring.strong rg⟩

theorem paired_factors (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (h : RootPosition d ι dL e w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (ho : OpenAt F n) (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J)
    (hl : ∀ v, ι.tangent v ∈ subgroupLie (moving_group F n))
    (r : dL.CascadeParameters) :
    let y := lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩
    let x := psiPoint red ⟨n,hi⟩
    letI := Multiplicity.lie_finite red y
    letI := Multiplicity.group_finite red x
    let X := G.coneAction red.smooth
    let Y := G.involutionAction red.smooth
    let p := coneEval y.val y.property
    let q := involutionEval n hi
    ∃ D : ℕ,
      Cover red F D (f_w w) X p (lieAct red y) (atRep y.property) ∧
      Cover red F D (f_w w) Y q (groupAction red x) (groupPoint red x) ∧
      BorelFactor F n (X.schemeStabilizer p) (X.stabilizer p) (upperOn d J) ∧
      BorelFactor F n (Y.schemeStabilizer q) (Y.stabilizer q) (upperOn d J) := by
  intro y x X Y p q
  let := Multiplicity.lie_finite red y
  let := Multiplicity.group_finite red x
  obtain ⟨hy,hop,hsc⟩ := cascade_scheme red redL hι h hn hi ho hj r
  obtain ⟨D,hc,_⟩ := point_cover red d hn hi ho y hy.symm hop
  have hx : expPoint red x = ⟨n,hi⟩ := expPoint_psiPoint red _
  have he : atE red x = q := congrArg G.involutionPoints.symm hx
  obtain ⟨D',_,hg⟩ := point_cover red d hn hi ho x
    (by rw [hx]) (by rw [hx]; exact ho)
  rw [he] at hg
  have hD : D = D' := by
    rw [← hc.rank,← hg.rank,Multiplicity.model_rank (cone_model red.smooth y.property)]
    have rg := Multiplicity.model_rank (group_model red x)
    rw [he] at rg
    rw [rg,← orbit_differential_rank red y,
      involution_rank_conjugate red.smooth _ hi hy.symm]
  subst D'
  refine ⟨D,hc,hg,?_,?_⟩
  · exact borel_factor red hn hi ho hj hsc (cone_stabilizer_connected red _)
      (OrbitFieldChain.height_one (OrbitFieldChain.observed_cone red _) (cone_full red y))
      hc.tangent_excess (lie_lower red redL hι h hn hi hl r)
  have hf := group_full red x (cone_full red x)
  rw [he] at hf
  exact borel_factor red hn hi ho hj (group_scheme red hn hi ho hj)
    (involution_stabilizer_connected red hi)
    (OrbitFieldChain.height_one (OrbitFieldChain.observed_group red _) hf)
    hg.tangent_excess (group_lower red redL hι h hn hi hl r)

end PhaseTwo.ManuscriptOrbit
