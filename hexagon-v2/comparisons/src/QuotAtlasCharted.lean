import QuotAtlasSheafCharts

/-! A finite normal separated affine atlas of the literal subspace,
including the cover on its own sheaf and all chart point maps. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R A B C : Type} [Field K] [CommRing R] [Algebra K R] {U : Set R}
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag}

def Charted (K : Type) [Field K] [Algebra K R] (U : Set R) : Prop :=
  ∃ (_ : IrreducibleSpace (zariski U)) (L : Finset {b : R // b ∈ U ∧ b ≠ 0}),
    ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
      let P := GivenSheaf.concrete (openRings K E U)
      ∃ (T : L → Subalgebra K E) (_ : ∀ i, Algebra R (T i)) (_ : ∀ i, IsScalarTower R (T i) E)
        (_ : ∀ i, IsScalarTower K R (T i)) (_ : ∀ i : L, IsLocalization.Away i.val.val (T i))
        (_ : ∀ i, IsFractionRing (T i) E) (_ : ∀ i, IsIntegrallyClosed (T i))
        (_ : ∀ i, Algebra.FiniteType K (T i)) (a : P.Cover T),
        letI := local_of_cover a.charts a.cover
        ClosedDiagonal a.charts ∧ P.stalks = openRings K E U ∧
        (∀ i p, ((a.charts i).pt p).val = comap (algebraMap R (T i)) p) ∧
        ∀ i x, x ∈ a.dom i ↔ x.val ∈ basicOpen i.val.val

theorem charted (K : Type) [Field K] [Algebra K R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra.FiniteType K R]
    (hi : IsIrreducible (zariski U : Set (PrimeSpectrum R)))
    (hc : IsCompact (zariski U : Set (PrimeSpectrum R))) : Charted K U := by
  let := isIrreducible_iff_irreducibleSpace.mp hi
  obtain ⟨L,hL⟩ := finite_basic hc
  refine ⟨inferInstance,L,?_⟩
  intro E _ _ _ _ _ P
  choose T alg tower tower' loc props using fun i : L => chart_ring K E i.val.property.2
  let := alg
  let := tower
  let := tower'
  let := loc
  let : ∀ i, IsFractionRing (T i) E := fun i => (props i).1
  let : ∀ i, IsIntegrallyClosed (T i) := fun i => (props i).2.1
  let : ∀ i, Algebra.FiniteType K (T i) := fun i => (props i).2.2
  let c : ∀ i : L, Affine (openRings K E U) (T i) :=
    fun i => affineChart U i.val.val i.val.property.1 (T i)
  have cover (x : zariski U) : ∃ i, x ∈ (c i).domain := by
    obtain ⟨i,hx⟩ := hL x
    exact ⟨i,(affineChart_mem i.val.property.1 (T i) x).mpr hx⟩
  let : ∀ x, IsLocalRing (openRings K E U x) := fun x => Base.localRings K R E x.val
  have closed : ClosedDiagonal c := fun i j => chart_closed i.val.property.1 j.val.property.1
  let a := GivenSheaf.of_charts c cover
  refine ⟨T,alg,tower,tower',loc,inferInstance,inferInstance,inferInstance,a,
    concrete_closed c cover (open_reps K E U) closed,GivenSheaf.recover (open_reps K E U),
    ?_,fun i x => affineChart_mem i.val.property.1 (T i) x⟩
  intro i p
  exact congrArg Subtype.val (congrFun (concrete_chart c cover i) p)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants} {D : ℕ}

theorem root_charted (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f)) :
    Charted K (charts (Y.orbitRoot y f red.smooth)) := by
  let := red.domain
  let := source_finite red row
  let := source_domain red row
  let := source_normal red row
  have hi := spectrum_image (root_injective red.smooth e row) (root_charts red e row Z hf he)
  obtain ⟨ir,compact,_⟩ := open_geometry (K := K) hi
  exact charted K ir compact

#print axioms charted
#print axioms root_charted

end
end QuotAtlas
