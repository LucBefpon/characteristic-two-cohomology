import PhaseTwo.ManuscriptPicardLabelAction
import PhaseTwo.IntervalUpper

/-!
# Corollary 10.3, compatibility of the open Borel orbits

The preimage of a nonempty principal open downstairs meets the open
Borel orbit upstairs. Density suffices, even for inseparable isogenies.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Labels

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AstraSprint.Orbit CharTwo.Extension.Integration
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

open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
variable {n : Y.Point K} {y : G.Point K}
    {w : H.P ≃ₗ[ℤ] H.P} {v : F.P ≃ₗ[ℤ] F.P} {j : H.P →ₗ[ℤ] F.P}

theorem Aligned.orbits (h : Aligned ρ F H) (red : G.Reductive) (hρ : SchemeCover ρ)
    (ho : OpenAt F n) (hc : IsConj ((project ρ).point n) y) (hy : OpenAt H y) :
    UpperConj H y ((project ρ).point n) := by
  obtain ⟨a,ha,hu⟩ := hy
  have hn : ¬ ∀ b ∈ F.plus, (b * n * b⁻¹).eval ((project ρ).pull a) = 0 := by
    intro he
    obtain ⟨g,hg⟩ := isConj_iff.mp hc
    obtain ⟨u,z,hz,he'⟩ := split red hρ g
    have ht := group_borel_dense hρ.reductive ho _ he u
    rw [← Hom.point_eval,project_conj hz he',hg] at ht
    exact ha ht
  push Not at hn
  obtain ⟨b,hb,hb'⟩ := hn
  rw [← Hom.point_eval,map_mul,map_mul,map_inv] at hb'
  have hs : UpperConj H ((project ρ).point n)
      ((project ρ).point b * (project ρ).point n * ((project ρ).point b)⁻¹) :=
    ⟨_,h.upper b hb,rfl⟩
  exact UpperConj.trans (hu _ (hc.symm.trans hs.conj) hb') hs.symm

/-- An upstairs normalizer on the open orbit projects to the prescribed
open cell, including when the chosen representative of the cell is
itself not the involution. -/
theorem Aligned.label (h : Aligned ρ F H) (red : G.Reductive) (hρ : SchemeCover ρ)
    (d : H.Data) (hn : F.Implements n v.toLinearMap) (ho : OpenAt F n)
    {t : G.Point K} (hc : IsConj t ((project ρ).point n))
    (hy : H.Implements y w.toLinearMap) (he : OpenCell H t y) :
    H.Implements ((project ρ).point n) w.toLinearMap ∧ OpenAt H ((project ρ).point n) := by
  obtain ⟨u,hu⟩ := h.push red hρ hn
  have h₀ : OpenAt H ((project ρ).point n) := by
    obtain ⟨a,_,b,_,h',h''⟩ := he
    exact (h.orbits red hρ ho (hc.symm.trans h') h'').openAt h''
  have h₁ : OpenCell H t ((project ρ).point n) := by
    refine ⟨1,H.plus.one_mem,1,H.plus.one_mem,?_⟩
    rw [one_mul,mul_one]
    exact ⟨hc,h₀⟩
  have hw := open_cell_unique red d hu hy h₁ he
  subst u
  exact ⟨hu,h₀⟩


end PhaseTwo.ManuscriptPicard.Labels
