import ProjBridgeDehomogenize

/-! The projective model has exactly the expected affine charts, also
topologically. Its topology is the Zariski topology on homogeneous primes. -/
noncomputable section
namespace ProjBridge.Coordinates
open MvPolynomial PrimeSpectrum TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {T : ι → Subalgebra K E}
    (p : Coordinates T)

theorem homogeneous_neighborhood (q : p.Model) (W : Set p.Model) (hw : IsOpen W) (hq : q ∈ W) :
    ∃ (n : ℕ) (f : MvPolynomial ι K), f.IsHomogeneous n ∧ f ∉ q.val.val.asIdeal ∧
      ∀ r : p.Model, f ∉ r.val.val.asIdeal → r ∈ W := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hw
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨_,⟨f,rfl⟩,hf,hsub⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := q.val.val) hq hU
  have he : ¬∀ n, homogeneousComponent n f ∈ q.val.val.asIdeal :=
    fun h => hf ((mem_iff_homogeneousComponent_mem q.val.property.1 f).mpr h)
  obtain ⟨n,hn⟩ := not_forall.mp he
  refine ⟨n,homogeneousComponent n f,homogeneousComponent_isHomogeneous _ _,hn,fun r hr => ?_⟩
  apply hsub (a := r.val.val)
  exact fun h => hr ((mem_iff_homogeneousComponent_mem r.val.property.1 f).mp h n)

theorem open_nonzero (f : MvPolynomial ι K) :
    IsOpen {q : p.Model | f ∉ q.val.val.asIdeal} :=
  (isOpen_basicOpen (a := f)).preimage (continuous_subtype_val.comp continuous_subtype_val)

variable (i : ι)

theorem chart_continuous : Continuous (p.fromChart i) := by
  rw [continuous_def]
  intro W hw
  apply isOpen_iff_forall_mem_open.mpr
  intro q hq
  obtain ⟨n,f,hf,hn,hs⟩ := p.homogeneous_neighborhood _ W hw hq
  refine ⟨basicOpen (p.chartMap i f),?_,isOpen_basicOpen,mt (p.fromChart_mem i q hf).mpr hn⟩
  intro r hr
  exact hs _ (mt (p.fromChart_mem i r hf).mp hr)

theorem chart_image {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) :
    p.fromChart i '' (basicOpen (p.chartMap i f) : Set (PrimeSpectrum (T i))) =
      {q : p.Model | X i ∉ q.val.val.asIdeal} ∩ {q : p.Model | f ∉ q.val.val.asIdeal} := by
  rw [← p.chart_range i]
  apply Set.ext
  intro q
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨⟨r,rfl⟩,mt (p.fromChart_mem i r hf).mp hr⟩
  · rintro ⟨⟨r,rfl⟩,hr⟩
    exact ⟨r,mt (p.fromChart_mem i r hf).mpr hr,rfl⟩

theorem chart_open : IsOpenMap (p.fromChart i) := by
  apply isTopologicalBasis_basic_opens.isOpenMap_iff.mpr
  rintro _ ⟨b,rfl⟩
  obtain ⟨n,f,hf,rfl⟩ := p.lift_homogeneous i b
  rw [p.chart_image i hf]
  exact (p.open_nonzero _).inter (p.open_nonzero _)

theorem chart_embedding : Topology.IsOpenEmbedding (p.fromChart i) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (p.chart_continuous i)
    (p.fromChart_injective i) (p.chart_open i)

end ProjBridge.Coordinates
end
