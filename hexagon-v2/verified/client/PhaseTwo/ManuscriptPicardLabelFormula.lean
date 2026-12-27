import PhaseTwo.ManuscriptPicardLabelLift
import PhaseTwo.ManuscriptPicardLabelUnique

/-!
# Corollary 10.3, the two Picard groups for a fixed open label

The lifted action is uniquely determined by the ambient action, independently
of the chosen normalizer representative. The formula uses the full kernel of
the central cover and the scheme image of one minus this lifted action.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Labels

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Derived _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 180000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Y : AffineGroup K A} {G : AffineGroup K C} {ρ : Y.Hom (Der G)}
    {F : Y.Flag} {H : G.Flag} {d : H.Data}

open _root_.PhaseTwo.Residual

def Formula (red : G.Reductive) (x : Null G) (ρ : Y.Hom (Der G))
    (q : F.Data) (j : H.P →ₗ[ℤ] F.P) (w : H.P ≃ₗ[ℤ] H.P) : Prop :=
  ∃ v : F.P ≃ₗ[ℤ] F.P,
    (∀ a, j (w a) = v (j a)) ∧
    (∀ u : F.P ≃ₗ[ℤ] F.P, (∀ a, j (w a) = u (j a)) → u = v) ∧
    PicPaired red x ρ q v ∧
    (∃ n : Y.Point K, F.Implements n v.toLinearMap ∧ n^2 = 1 ∧ OpenAt F n ∧
      IsConj (expPoint red x).val ((project ρ).point n) ∧
      H.Implements ((project ρ).point n) w.toLinearMap ∧ OpenAt H ((project ρ).point n)) ∧
    ∀ y : G.Point K, IsConj (expPoint red x).val y → H.Implements y w.toLinearMap →
      OpenAt H y → ∃ m : Y.Point K, (project ρ).point m = y ∧
        F.Implements m v.toLinearMap ∧ m^2 = 1 ∧ OpenAt F m

variable {j : H.P →ₗ[ℤ] F.P} {y : G.Point K} {w : H.P ≃ₗ[ℤ] H.P}

theorem Aligned.picard (h : Aligned ρ F H) (red : G.Reductive) (hρ : SchemeCover ρ)
    (hp : Placed H j (project ρ) F.T) (d : H.Data) (q : F.Data) (x : Null G)
    (hy : H.Implements y w.toLinearMap) (he : OpenCell H (expPoint red x).val y) :
    Formula red x ρ q j w := by
  obtain ⟨n,v,hn,hi,ho,hc⟩ := pair_lift red x hρ q
  obtain ⟨hw,hop⟩ := h.label red hρ d hn ho hc hy he
  have hv := action hp hn hw
  have hu (u : F.P ≃ₗ[ℤ] F.P) (hu : ∀ a, j (w a) = u (j a)) : u = v :=
    h.unique red hρ hp d q hu hv
  refine ⟨v,hv,hu,(paired red x hρ q hn hi ho hc).pic,⟨n,hn,hi,ho,hc,hw,hop⟩,?_⟩
  intro z hz hz' ho'
  obtain ⟨m,u,hm,hm',hi',ho''⟩ := h.lift red hρ d q x hz hz' ho'
  rw [← hm] at hz'
  rw [hu u (action hp hm' hz')] at hm'
  exact ⟨m,hm,hm',hi',ho''⟩


end PhaseTwo.ManuscriptPicard.Labels
