import PhaseTwo.ManuscriptInterval

/-! # Corollary 9.4. Starting with arbitrary containing orbit closures -/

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


def Applies (red : G.Reductive) (d : F.Data) (x x₀ : Null G) : Prop :=
  ∃ (I J : Finset F.P) (i : PairedIndex.{u} red d x I) (t : PairedIndex.{u} red d x₀ J),
    I ⊆ J ∧
    (∃ (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P), IsConj (expPoint red x₀).val n ∧
      OpenAt F n ∧ F.Implements n w.toLinearMap) ∧
    ∀ (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P), IsConj (expPoint red x₀).val n →
      OpenAt F n → F.Implements n w.toLinearMap → Models i t n w

/-- Use containment of either pair of closures. No charts, labels,
representatives, residual groups or transverse points need to be supplied. -/
theorem geometric (red : G.Reductive) (d : F.Data) (x x₀ : Null G) :
    (coneIdeal x ≤ coneIdeal x₀ ↔ Applies.{u} red d x x₀) ∧
    (groupIdeal red x ≤ groupIdeal red x₀ ↔ Applies.{u} red d x x₀) := by
  have h : coneIdeal x ≤ coneIdeal x₀ ↔ Applies.{u} red d x x₀ := by
    constructor
    · intro he
      obtain ⟨I,i,_⟩ := index_unique.{u} red d x
      obtain ⟨J,t,_⟩ := index_unique.{u} red d x₀
      have hij := (interval_order i.stable t.stable i.lie t.lie).1.mp he
      obtain ⟨n,hn,_,ho,w,hw,_⟩ := exists_open_normalizer red d _ (expPoint red x₀).property
      exact ⟨I,J,i,t,hij,⟨n,w,hn,ho,hw⟩,fun _ _ => corollary_9_4 i t hij⟩
    rintro ⟨I,J,i,t,hij,_⟩
    exact (interval_order i.stable t.stable i.lie t.lie).1.mpr hij
  exact ⟨h,(inclusion_iff red x x₀).symm.trans h⟩

/-- Group representatives can be prescribed directly. Their preimages
under the pairing are recovered inside the theorem. -/
theorem group_geometric (red : G.Reductive) (d : F.Data) (a b : G.Point K)
    (ha : a^2 = 1) (hb : b^2 = 1) :
    ∃ x x₀ : Null G, (expPoint red x).val = a ∧ (expPoint red x₀).val = b ∧
      (On red x b ↔ Applies.{u} red d x x₀) := by
  obtain ⟨x,hx⟩ := (expEquiv red).surjective ⟨a,ha⟩
  obtain ⟨x₀,hx₀⟩ := (expEquiv red).surjective ⟨b,hb⟩
  have he : (expPoint red x₀).val = b := congrArg Subtype.val hx₀
  refine ⟨x,x₀,congrArg Subtype.val hx,he,?_⟩
  rw [← he,on_group_ideal]
  exact (geometric red d x x₀).2

end
end PhaseTwo.ManuscriptInterval
