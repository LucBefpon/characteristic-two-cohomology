import PhaseTwo.ManuscriptVolumeRootGrading
import PhaseTwo.ManuscriptVolumeRootParameters
import PhaseTwo.ManuscriptVolumeCanonical

/-!
# The absolute degree of the generator at the cascade representative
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

open CharTwo.Vertex CharTwo.Vertex.Free CharTwo.Extension
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

def HasGenerator (red : G.Reductive) (x : Null G) (D : ℕ) (k : ℤ) : Prop :=
  ∃ (m : ℕ) (σ : Type) (_ : Fintype σ) (r : σ → S red x),
    Fintype.card σ = D ∧ System K (ordinary red x) m r ∧
    Generator (scale red x) r ((m:ℤ)*Fintype.card σ - k)

theorem generator (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (hl : (ι.point (R := K)).range ≤ moving_group F n)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (h : RootPosition d ι dL e w) (r : dL.CascadeParameters)
    (hj : OppositionStable d J)
    (hs : let y := lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩
          FaceConclusion.{0} red d J (lieAct red y) (lieU red y))
    (hc : let y := lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩
          IsConj (expPoint red y).val n) :
    let y := lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩
    HasGenerator red y (D_J d J) (d.degree (deltaFace d J) / 2 + additive dL) := by
  intro y
  let : Algebra.FiniteType K (lieRing red y) := hs.ring.finite
  have ha := fun h' => CReview.open_action h' hj hs hc ho hn
  have hb := fun a ha => CReview.fixed_iff_subsystem hj hs hc ho hn (a := a) ha
  have ht := relative_dual red redL hι hl hn hi ho hj ha hb h r
  obtain ⟨m,σ,hσ,q,hc,hq,hg⟩ := parameters red y hj hs
  refine ⟨m,σ,hσ,incl red y ∘ q,hc,polynomial_system (incl red y) (incl_inj red y)
    (incl_finite red y) hq (fun i => scale_part (hq.degree i)),?_⟩
  have he := (degree_det red redL hι hj ha hb h).1
  have he' : (m:ℤ)*Fintype.card σ - (d.degree (deltaFace d J) / 2 + additive dL) =
      d.degree (deltaFace d J) / 2 - additive dL +
        ((m:ℤ)*Fintype.card σ - d.degree (deltaFace d J)) := by omega
  rw [he']
  exact polynomial_tower (incl red y) (twistB_incl red y) hg ht

omit [Algebra.FiniteType K B] in
theorem canonical_of_generator {red : G.Reductive} {x : Null G}
    (h : FaceConclusion.{0} red d J (lieAct red x) (lieU red x))
    {k : ℤ} (hg : HasGenerator red x (D_J d J) k) :
    CanonicalForm (scale red x) (ordinary red x) (D_J d J) k := by
  obtain ⟨m,σ,hσ,q,hc,hs,hg⟩ := hg
  have hz := shift_of_generator (fun _ _ => Iff.rfl) hs hg
  refine ⟨⟨ordinaryGrading red x⟩,ordinaryConnected red x,?_,⟨m,σ,hσ,q,hc,hs,hz⟩,
    gorenstein_of_shift (ordinaryGrading red x) hs hz⟩
  exact (dim_eq_of_squares_inclusion (inj red x) (normal red x).injective
    (normal red x).squares).trans h.dimension

end
end PhaseTwo.ManuscriptVolume
