import PhaseTwo.ManuscriptOrbitLieSlices
import PhaseTwo.ManuscriptOrbitLieCascade
import PhaseTwo.ManuscriptOrbitLieAdd

/-!
# The central translations in an orbit fiber

We first prove the two infinitesimal bounds on the chosen cascade in
the moving Levi. Centrality makes both bounds invariant under a change
of representative.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

structure Bounds (redY : Y.Reductive) (π : Y.Hom G) (y : Null Y) (F : Y.Flag)
    (w : F.P ≃ₗ[ℤ] F.P) : Prop where
  lower : minus π F w ≤ (Y.model.ad y.val).range
  upper : ∀ {R : Type} [CommRing R] [Algebra K R] (g : Y.Point R),
    KernelOne π (diff redY y g) → first (minus π F w) (diff redY y g)

omit [IsAlgClosed K] [Algebra.FiniteType K C] in
theorem Bounds.of_tr (hπ : CentralIsogeny π) (f : Y.Point K)
    (h : Bounds redY π (tr y f) F w) : Bounds redY π y F w := by
  constructor
  · intro v hv
    obtain ⟨u,hu⟩ := h.lower hv
    refine ⟨localAd f⁻¹ u,?_⟩
    apply (localAdEquiv f).injective
    change localAd f _ = localAd f _
    rw [← localAd_ad,← localAd_mul,mul_inv_cancel,localAd_one,hπ.tangent_ker_localAd hv.1]
    exact hu
  intro R _ _ g hg
  have he := diff_tr hπ hg f
  rw [← he]
  exact h.upper _ (he.symm ▸ hg)

theorem bounds_cascade (red : G.Reductive) (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (redD : D.Reductive) (hι : IsLevi ι)
    (h : RootPosition d ι dD e w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (ho : OpenAt F n) (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J₀)
    (hl : ∀ v, ι.tangent v ∈ subgroupLie (moving_group F n))
    (hp : ∀ {R : Type} [CommRing R] [Algebra K R],
      (closed (moving_group F n)).points R ≤ (ι.point (R := R)).range)
    (r : dD.CascadeParameters) :
    Bounds redY π (lieImage ι ⟨r.X,(r.manuscript redD).2.1⟩) F w := by
  let q : Null D := ⟨r.X,(r.manuscript redD).2.1⟩
  let y := lieImage ι q
  refine ⟨minus_ad redD hι h hπ r,?_⟩
  intro R _ _ g hg
  obtain ⟨s,T,ht,hL,hu⟩ := torus_joint redY redD hι h hn hi ho hj hl r
  have hm : g ∈ (fiber red π (lieImage π y)).points R :=
    (fiber_iff red redY (y := y) rfl g).mpr (projection hg)
  obtain ⟨b,hb,hb'⟩ := reduction redY hπ (y := y) rfl ht hu hm
  rw [hL] at hb
  obtain ⟨a,rfl⟩ := hp hb
  refine ⟨fun l => ?_,hg.2⟩
  have hk := coeff_kernel hg l
  refine from_levi redD hι h hn (coeff_diff redD q a l) ?_ hk
    (hπ.tangent_ker_in_torus redY F.T F.maximal hk)
  rw [coeff_image redY redD rfl,diff,diff,hb']

theorem bounds (red : G.Reductive) (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (d : F.Data) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (ho : OpenAt F n) (hc : IsConj (expPoint redY y).val n) :
    Bounds redY π y F w := by
  obtain ⟨J,⟨hj,hx,_⟩,_⟩ := paired_face.{0} redY d y
  have hs (a : F.P) (ha : a ∈ d.roots) := CReview.fixed_iff_subsystem hj hx hc ho hn ha
  let H := moving_group F n
  obtain ⟨redD,hι,_,_,FD,dD,e,h,_⟩ := moving_data redY d hn ((invol_iff _).mp hi)
  obtain ⟨r⟩ := dD.cascadeParameters_exist redD
  have hb := bounds_cascade red redY hπ redD hι h hn hi ho hs
    (fun v => (Hull.tangent H).le ⟨v,rfl⟩) (fun hp => hp) r
  let z := lieImage (Hull.incl H) ⟨r.X,(r.manuscript redD).2.1⟩
  have he : IsConj n (expPoint redY z).val := (cascade_scheme redY redD hι h hn hi ho hs r).1
  obtain ⟨f,hf⟩ := isConj_iff.mp (hc.trans he)
  have ht : tr y f = z := by
    have h' : expPoint redY (tr y f) = expPoint redY z :=
      Subtype.ext ((expPoint_equivariant redY f y).trans hf)
    exact (Function.LeftInverse.injective (psiPoint_expPoint redY)) h'
  apply Bounds.of_tr hπ f
  rwa [ht]

end PhaseTwo.ManuscriptOrbit.LieTranslation
