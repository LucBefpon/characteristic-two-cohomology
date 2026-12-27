import PhaseTwo.ManuscriptVolumeRootDescend
import PhaseTwo.ManuscriptVolumeRootFactor
import PhaseTwo.ManuscriptVolumeRootBase

/-!
# Relative duality and ordinary polynomial dilation
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open CharTwo.Vertex CharTwo.Highest CharTwo.Extension
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart Module
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

def twistB (red : G.Reductive) (y : Null G) (c : Kˣ) : lieRing red y ≃ₐ[K] lieRing red y :=
  (base_equiv red y c).choose

theorem twistB_incl (red : G.Reductive) (y : Null G) (c : Kˣ) (b : lieRing red y) :
    scale red y c (incl red y b) = incl red y (twistB red y c b) :=
  (base_equiv red y c).choose_spec b

theorem twistB_part {red : G.Reductive} {y : Null G} {m : ℤ} {b : lieRing red y}
    (hb : part red y m b) (c : Kˣ) : twistB red y c b = ((c^m : Kˣ) : K) • b :=
  incl_inj red y (by rw [← twistB_incl,scale_part hb,map_smul])

omit [Algebra.FiniteType K B] in
theorem covariant (red : G.Reductive) (d : F.Data) (y : Null G)
    {I : Type} [Fintype I] {v : I → G.lie} (hv : Frame (G.model.ad y.val) v)
    (hd : ∀ u : I → S red y, jac v u ∈ S red y) :
    let _ := (incl red y).toAlgebra
    ∃ (a : I → A) (t : S red y →ₗ[lieRing red y] lieRing red y),
      Perfect t ∧ Covariant K t (fun i => form red y (a i))
        (⟨jac v (fun i => form red y (a i)),hd _⟩ : S red y) := by
  let := red.domain
  let := G.finite_lie
  obtain ⟨_,⟨_,hf,_⟩,_⟩ := paired_face.{0} red d y
  let := hf.ring.domain
  let := hf.ring.normal
  obtain ⟨a,ha⟩ := linear_test red y hv
  have ht := (cone_model red.smooth y.property).bounds red.smooth (cone_full red y)
  refine ⟨a,orbit red.smooth ht ?_ hd (fun i => form red y (a i)) (by rw [ha];exact one_ne_zero)⟩
  rw [OrbitRank.sameRank ((OrbitFieldStabilizer.model_kernel (cone_model red.smooth y.property)).trans
    (coneDifferential_ker red.smooth _ _))]
  exact hv.rank

theorem relative_dual (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (hl : (ι.point (R := K)).range ≤ moving_group F n)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (hj : OppositionStable d J)
    (hw : ∀ hs : d.RootSupport, ∀ a, w a = d.w₀ (w_J hs hj.1 a))
    (hf : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J)
    (h : RootPosition d ι dL e w)
    (r : dL.CascadeParameters) :
    let y := lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩
    let _ := (incl red y).toAlgebra
    ∃ t : S red y →ₗ[lieRing red y] lieRing red y, Perfect t ∧
      ∀ (c : Kˣ) (a : S red y), t (scale red y c a) =
        (↑(c ^ (d.degree (deltaFace d J) / 2 - additive dL)) : K) • twistB red y c (t a) := by
  intro y
  let := red.domain
  let := redL.domain
  let := (incl red y).toAlgebra
  obtain ⟨p,hp,he⟩ := r.extend redL
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let q := rank.rootGroups hd
  have hq : q.RootSpaces := rank.spaces hd
  obtain ⟨s,t,hD,hv⟩ := assemble red redL hι h hn hi ho hf r hq hp he
  have hH := test_cascade red redL hι hl h hn hi ho r
  have hg : fixed_torus F n ≤ stab red y := by
    intro g h'
    exact (mem_cone_stabilizer_iff red.smooth y.property g).mpr
      (cascade_fixed red redL h hn hi hf r g
        ((show fixed_torus F n ≤ fixed_torus F n ⊔ upperOn d J from le_sup_left) h'))
  have hu := integral red y h hn hi hp (outside_mem red redL hj hw hf h) hH hg hD hv
  obtain ⟨a,f,hf',hf''⟩ := covariant red d y hv hu
  refine ⟨f,hf',?_⟩
  intro c
  obtain ⟨u,M,h₁,h₂,h₃⟩ := factor red redL hι hj hw hf h r c q p s t
  apply hf'' (scale red y c).toAlgHom (twistB red y c) (twistB_incl red y c)
    (c:K) ((c:K) ^ Fintype.card (Idx d J dL e) * volumeDet M) _
    (fun i => scale_form red y c (a i)) (rotate red h₁ h₂ a (hu _))
  rw [h₃,mul_left_comm,← Units.val_mul,← zpow_add,add_neg_cancel,zpow_zero,Units.val_one,mul_one]

end
end PhaseTwo.ManuscriptVolume
