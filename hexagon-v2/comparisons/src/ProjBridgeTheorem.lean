import ProjBridgeApplications
import ProjBridgeLocusSheaf
import ProjBridgeNormal

/-! The projective clause of Theorem 8.6 on an actual closed locus.
The target is built from an arbitrary relevant homogeneous prime.
Its structure sheaf, its affine cover and its O(1) are all constructed. -/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen QuotAtlas
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding
open scoped TensorProduct
attribute [local instance] ProjectiveIdeal.fraction ProjectiveSpace.nonempty
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 175000

variable {K A R B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {D : G.Flag}

/-- X and j specify the source of the immersion. The target inputs are
a homogeneous prime, normal local rings, an open immersion and the
product action tests. All indices, including the function field Q of
the source, are universally quantified. -/
def ClosedLoci (red : G.Reductive) (X : G.AlgebraAction R) (j : R →ₐ[K] A) : Prop :=
  ∀ (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    (ι : Type) [Finite ι] (J : ProjectiveSpace ι K) (k : J.Active),
    (∀ y, IsIntegrallyClosed (J.rings k y)) →
    ∀ (F : RingedMap (J.sheaf k).stalks (openRings K Q (charts j)))
      (hf : Topology.IsOpenEmbedding F.pt), StalkIso F →
      let O : Opens ↥J.locus := ⟨Set.range F.pt,hf.isOpen_range⟩
      let w : O ≃ₜ zariski (charts j) := hf.isEmbedding.toHomeomorph.symm
      letI := productDomain red (J.reduced.functionField k)
      let T := J.reduced.charts k
      letI : ∀ i, IsDomain (T i ⊗[K] A) := fun i => Product.chartDomain (T i) A
      ∀ f : ∀ i, PrimeSpectrum (T i ⊗[K] A) → ↥J.locus,
        (∀ i, (J.sheaf k).HasPullback (Product.source (T i) A) (f i)) →
        (∀ i, QuotAtlas.OnClosed X (J.cover k) w i (f i)) →
          ProjectiveConclusion (J.reduced.coordinates k) (J.cover k)

theorem closed_loci {red : G.Reductive} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    (h : ProjectiveEmbeddings red X j) : ClosedLoci red X j := by
  intro Q _ _ _ _ _ ι _ J k hn
  have hst : ∀ y, IsIntegrallyClosed ((J.sheaf k).stalks y) := by rw [J.stalks]; exact hn
  let := (normal_iff (J.cover k)).mp hst
  exact h Q (J.reduced.functionField k) ↥J.locus J.Active (J.sheaf k) (J.reduced.charts k)
    (J.reduced.coordinates k) (J.cover k) (J.overlaps k)

variable [IsAlgClosed K]

def ClosedAtMark (red : G.Reductive) (Y : G.AlgebraAction B) (y : B →ₐ[K] K) : Prop :=
  ClosedLoci red (firstUntwist Y red.smooth) (firstRoot red Y y)

theorem theorem8_6_closed (red : G.Reductive) (d : D.Data) (x : Null G) :
    ClosedAtMark red (lieAct red x) (atRep x.property) ∧
      ClosedAtMark red (groupAction red x) (groupPoint red x) := by
  obtain ⟨hl,hg⟩ := theorem8_6_projective red d x
  exact ⟨closed_loci hl,closed_loci hg⟩

theorem theorem8_6_group_closed (red : G.Reductive) (d : D.Data)
    (t : {t : G.Point K // t^2 = 1}) :
    let x := psiPoint red t
    ClosedAtMark red (groupAction red x) (groupPoint red x) :=
  closed_loci (theorem8_6_group_projective red d t)

end ProjBridge
end
