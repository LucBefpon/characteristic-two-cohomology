import PhaseTwo.ManuscriptIntervalGeometric
import CharTwo.Main

/-! # Corollary 9.4. The two printed representatives and arbitrary pairs of closures -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Slice _root_.PhaseTwo.Spectrum
open _root_.PhaseTwo.Interval CharTwo.Extension.OrbitGeometry
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}
variable {x₀ : Null G} {c : GroupCoord red x →ₐ[K] K} {y₀ : G.Point K}
    {v₀ : F.P ≃ₗ[ℤ] F.P} {k₀ : GroupCoord red x₀ →ₐ[K] K}
variable {Lx : Coord x.property →ₐ[K] K} {a : F.P} {p : d.RootGroups}
open CharTwo.Lattice
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}


open CharTwo.Vertex CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open _root_.PhaseTwo.CReview _root_.PhaseTwo.ManuscriptOrbit.Models
open scoped Classical
universe u
variable {I J : Finset F.P}


/-- The Lie evaluation may be taken at the actual cascade in the moving
Levi of the specified open group representative. -/
theorem at_cascade (red : G.Reductive) (d : F.Data) (hx : On red x n)
    (ho : OpenAt F n) (hw : F.Implements n w.toLinearMap) :
    let H := moving_group F n
    ∃ (redL : (Hull.scheme H).Reductive) (D : (Hull.scheme H).Flag) (dL : D.Data)
        (e : D.P ≃ₗ[ℤ] F.P), IsLevi (Hull.incl H) ∧ RootPosition d (Hull.incl H) dL e w ∧
        Nonempty dL.CascadeParameters ∧
        ∀ r : dL.CascadeParameters,
        let X := lieImage (Hull.incl H) ⟨r.X,(r.manuscript redL).2.1⟩
        IsConj (expPoint red X).val n ∧
        ∃ (I J : Finset F.P) (i : PairedIndex.{u} red d x I)
          (t : PairedIndex.{u} red d X J), I ⊆ J ∧ Models i t n w := by
  intro H
  obtain ⟨redL,hι,_,_,D,dL,e,h,_⟩ := moving_data red d hw ((invol_iff _).mp hx.square)
  refine ⟨redL,D,dL,e,hι,h,dL.cascadeParameters_exist redL,?_⟩
  intro r X
  have hc : IsConj (expPoint red X).val n := cascade_conj red redL hι h hw hx.square r
  obtain ⟨b,hb⟩ := isConj_iff.mp hc.symm
  have hx' : On red x (expPoint red X).val := hb ▸ hx.conj b
  obtain ⟨I,i,_⟩ := index_unique.{u} red d x
  obtain ⟨J,t,_⟩ := index_unique.{u} red d X
  have hij := (interval_order i.stable t.stable i.lie t.lie).2.mp
    ((on_group_ideal red x X).mp hx')
  exact ⟨hc,I,J,i,t,hij,corollary_9_4 i t hij hc ho hw⟩

/-- All the indexing choices can be made for the given reductive group.
The containing closure and the marked orbit are arbitrary. -/
theorem any_pair (red : G.Reductive) :
    ∃ (F : G.Flag) (d : F.Data), ∀ x x₀ : Null G,
      (x₀.val ∈ Span.closure x ↔ Applies.{u} red d x x₀) ∧
      (On red x (expPoint red x₀).val ↔ Applies.{u} red d x x₀) := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  refine ⟨F,d,fun x x₀ => ?_⟩
  obtain ⟨hl,hg⟩ := geometric.{u} red d x x₀
  exact ⟨(on_lie_ideal red x x₀).trans hl,(on_group_ideal red x x₀).trans hg⟩

end
end PhaseTwo.ManuscriptInterval
