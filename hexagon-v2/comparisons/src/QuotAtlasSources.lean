import QuotAtlasCanonical
import QuotAtlasRealized

/-! The finite affine charts, product morphisms, cosets and uniqueness
comparisons for all the marked sources. The conclusions for the paired
marks include the instance of the atlas orbit theorem on W itself. -/
namespace QuotAtlas
open TopologicalSpace Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.OrbitOpen CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.Highest
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo PhaseTwo.Orbit PhaseTwo.Rep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {Y : G.AlgebraAction B} {y z : B →ₐ[K] K} {u : G.Point K}
    {f : C →ₐ[K] Y.firstInvariants} {D : ℕ}
    {Z : G.AlgebraAction C} {L : G.AlgebraAction R} {e : C ≃ₐ[K] R}
    {hf : Representation.FactorsFrobenius Z.rep} {hl : Representation.FactorsFrobenius L.rep}

def Source (red : G.Reductive) (J : G.SubgroupEquations)
    (X : G.AlgebraAction R) (j : R →ₐ[K] A) : Prop :=
  Canonical red J X j ∧ Realized red X j

theorem root_source [Algebra.FiniteType K B] (red : G.Reductive)
    (eq : z = y.comp (Y.act u⁻¹)) (row : Y.OrbitRow z f F D) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f)) :
    Source red (reduced Y y) (Z.untwist red.smooth hf) (Y.orbitRoot y f red.smooth) := by
  let := source_finite red row
  let := source_domain red row
  let := source_normal red row
  exact ⟨root_canonical red eq row Z hf he,realized red (root_injective red.smooth eq row)
    (root_quotient red eq row Z hf he) (root_equivariant red.smooth Z hf he)⟩

theorem reindexed_source [Algebra.FiniteType K B] (red : G.Reductive) (row : Y.OrbitRow y f F D)
    (hz : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    (he : (Z.untwist red.smooth hf).Equivariant (L.untwist red.smooth hl) (untwistIso e).toAlgHom)
    {j : Untwist K R →ₐ[K] A} (hj : j.comp (untwistIso e).toAlgHom = Y.orbitRoot y f red.smooth) :
    Source red (reduced Y y) (L.untwist red.smooth hl) j := by
  have h : y = y.comp (Y.act (1 : G.Point K)⁻¹) := by rw [inv_one,act_one]; rfl
  have hj' : j = Y.orbitRoot y (f.comp e.symm.toAlgHom) red.smooth := by
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := (untwistIso e).surjective a
    exact DFunLike.congr_fun (hj.trans (root_reindex e).symm) b
  subst j
  exact root_source red h (row_reindex row e) L hl
    (equiv_reindex (s := red.smooth) (Z := Z) (hf := hf) (hl := hl) he hz)

def DenseSources (red : G.Reductive) (p : d.RootGroups) : Prop :=
  ∃ hn : p.n^2 = 1,
    let Y := G.involutionAction red.smooth
    let y := involutionEval p.n hn
    let J := reduced Y y
    let X := G.coneAction red.smooth
    let x := psiPoint red ⟨p.n,hn⟩
    let z := coneEval x.val x.property
    Hull.ideal F.plus ⊔ J.ideal = Hull.ideal (T₀ d) ∧
    Source red J (G.tateUntwist red.smooth) (tateRoot red hn) ∧
    Source red J (firstUntwist Y red.smooth) (firstRoot red Y y) ∧
    Source red J (firstUntwist X red.smooth) (firstRoot red X z)

theorem dense_sources (red : G.Reductive) (p : d.RootGroups) : DenseSources red p := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨hn,row,_⟩ := dense_row red p
  have h : involutionEval p.n hn = (involutionEval p.n hn).comp
      ((G.involutionAction red.smooth).act (1 : G.Point K)⁻¹) := by
    rw [inv_one,act_one]
    rfl
  have hf := G.tate_factors red.smooth
  refine ⟨hn,dense_borel_ideal red p hn,
    root_source red h row G.tateAction hf (G.evalT_rational red.smooth),?_,?_⟩
  · exact reindexed_source (Z := G.tateAction) (hf := hf)
      (L := firstAction (G.involutionAction red.smooth) red.smooth)
      (hl := first_factors _ red.smooth) (e := red.tateEvaluation)
      red row (G.evalT_rational red.smooth) (involutionV_equivariant red) (dense_pull red hn)
  · have he : (G.tateUntwist red.smooth).Equivariant (firstUntwist (G.coneAction red.smooth)
        red.smooth) (coneV red).toAlgHom := coneV_equivariant red
    have hm := cone_mark red ⟨p.n,hn⟩
    rw [coneV_eq] at he hm
    exact reindexed_source (Z := G.tateAction) (hf := hf)
      (L := firstAction (G.coneAction red.smooth) red.smooth)
      (hl := first_factors _ red.smooth) (e := (splitting red).symm.trans red.extEvaluation)
      red row (G.evalT_rational red.smooth) he hm

def MarkedSource (red : G.Reductive) (Y : G.AlgebraAction B) (y : B →ₐ[K] K) : Prop :=
  let R := Untwist K Y.firstInvariants
  let j := firstRoot red Y y
  let X := firstUntwist Y red.smooth
  let W := zariski (charts j)
  Source red (reduced Y y) X j ∧
    ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
      letI : ∀ x, IsLocalRing (openRings K E (charts j) x) :=
        fun x => Base.localRings K R E x.val
      ∃ hs : (Base.action X E).Invariant ⊤ (W : Set (PrimeSpectrum R)),
        orbits X E W (openRings K E (charts j)) ((Base.action X E).onOpen hs)

theorem marked_source [Algebra.FiniteType K B] (red : G.Reductive)
    (r : Y.OrbitRow (move Y y u) (AlgHom.id K Y.firstInvariants) F D)
    (ho : OrbitResults red (firstUntwist Y red.smooth)) : MarkedSource red Y y := by
  have h := root_source red (move_eq Y y u) r (firstAction Y red.smooth)
    (first_factors Y red.smooth) (first_equivariant Y red.smooth)
  refine ⟨h,?_⟩
  intro E _ _ _ _ _
  obtain ⟨_,hs,applyEvery⟩ := h.2.2 E
  exact ⟨hs,applyEvery _ (ho E)⟩

theorem paired_sources (red : G.Reductive) (d : F.Data) (x : Null G) :
    MarkedSource red (lieAct red x) (atRep x.property) ∧
    MarkedSource red (groupAction red x) (groupPoint red x) := by
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,_,hl,_,hg,_⟩ := paired_rows red d x
  obtain ⟨al,ag⟩ := Char2Atlas.theorem8_6 red d x
  exact ⟨marked_source red hl al.2.2.2,marked_source red hg ag.2.2.2⟩

theorem quotient_comparison (red : G.Reductive) :
    ∃ (F : G.Flag) (d : F.Data),
      (DenseSpaces red d ∧ ∀ p : d.RootGroups, DensePresentations red p ∧ DenseSources red p) ∧
      (∀ x : Null G, PairedAt red d x ∧ MarkedSource red (lieAct red x) (atRep x.property) ∧
        MarkedSource red (groupAction red x) (groupPoint red x)) ∧
      ∀ t : {t : G.Point K // t^2 = 1}, InvolutionAt red d t ∧
        let x := psiPoint red t
        MarkedSource red (groupAction red x) (groupPoint red x) := by
  obtain ⟨F,d,⟨s,hp⟩,hx,ht⟩ := comparison red
  exact ⟨F,d,⟨s,fun p => ⟨hp p,dense_sources red p⟩⟩,
    fun x => ⟨hx x,paired_sources red d x⟩,
    fun t => ⟨ht t,(paired_sources red d (psiPoint red t)).2⟩⟩

#print axioms root_source
#print axioms dense_sources
#print axioms paired_sources
#print axioms quotient_comparison

end
end QuotAtlas
