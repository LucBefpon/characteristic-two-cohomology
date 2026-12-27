import Char2AtlasBuildAction
import Char2AtlasUnique

/-!
Build the actual release Embedding tests from an open in Spec R, a
separated affine cover and regularity on the product. We may start with
only a nonempty common open. Its translates provide a stable open.
-/
namespace Char2Atlas
open TopologicalSpace
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (translate translate_base)
open PhaseTwo.ManuscriptEmbedding.ChartModel (translate_mul translate_one)
open PhaseTwo.ManuscriptEmbedding.Atlas (UnitGerm Overlap Embedding)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    {L : Y → Subalgebra K E} {T : ι → Subalgebra K E} {O : Opens Y}
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [∀ i, IsFractionRing (T i) E] {c : ∀ i, Affine L (T i)}

omit [IsFractionRing R E] [∀ i, IsFractionRing (T i) E] in
theorem OrbitOpen.local_fraction (o : OrbitOpen R L O)
    (cover : ∀ y, ∃ i, y ∈ (c i).domain) {y : Y} (hy : y ∈ O) (z : L y) :
    ∃ b a : R, (∃ u : L y, (u : E) = algebraMap R E b ∧ IsUnit u) ∧
      (z : E) * algebraMap R E b = algebraMap R E a := by
  obtain ⟨i, p, rfl⟩ := cover y
  obtain ⟨V, hv, s, he⟩ := (c i).germ_surj p z z.property
  obtain ⟨W, hw, j, k, a, b, hu, h⟩ := o.present hy hv s
  refine ⟨b, a, ⟨germ L ⟨_, hw⟩ (baseOn o.regular k b), rfl, hu.map _⟩, ?_⟩
  rw [← he]
  exact congrArg (fun v : Sec L W => v.val ⟨_, hw⟩) h

theorem Affine.unit_germ [∀ y, IsLocalRing (L y)] {B : Subalgebra K E}
    [IsFractionRing B E] (d : Affine L B) (p : PrimeSpectrum B)
    (a : L (d.pt p)) (ha : IsUnit a) : UnitGerm p.asIdeal (a : E) := by
  obtain ⟨v, u, hv, he⟩ := (d.localRing p _).mp a.property
  exact ⟨v, u, hv, he, fun h => (IsLocalRing.notMem_maximalIdeal.mpr ha)
    (((d.marked p).satisfies hv he).choose_spec.mpr h)⟩

namespace Action
variable (α : Action X L)

/-- Complement of the union of the translates of O. -/
def outside (O : Opens Y) : Set Y := {y | ∀ g, α.move g y ∉ O}

theorem outside_closed (O : Opens Y) : IsClosed (α.outside O) := by
  have he : α.outside O = ⋂ g, α.move g ⁻¹' (O : Set Y)ᶜ :=
    Set.ext fun _ => by rw [Set.mem_iInter]; rfl
  rw [he]
  exact isClosed_iInter fun g => O.isOpen.isClosed_compl.preimage (α.cont g)

theorem outside_proper (h : (O : Set Y).Nonempty) : α.outside O ≠ Set.univ := by
  obtain ⟨y, hy⟩ := h
  intro e
  have hh : y ∈ α.outside O := e.symm ▸ Set.mem_univ y
  exact hh 1 (by rw [α.one]; exact hy)

theorem outside_invariant (O : Opens Y) : α.Invariant ⊤ (α.outside O) := by
  intro g _ y hy h
  rw [← α.mul]
  exact hy _

variable [∀ y, IsLocalRing (L y)]

theorem translated_overlap (o : OrbitOpen R L O)
    (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (i : ι) (p : PrimeSpectrum (T i)) (g : G.Point K)
    (hg : α.move g ((c i).pt p) ∈ O) : Overlap R p.asIdeal := by
  let y := (c i).pt p
  constructor
  · intro r
    have h := α.pull g y _ (o.regular (X.act g⁻¹ r) _ hg)
    rw [← translate_base, ← translate_mul, mul_inv_cancel, translate_one] at h
    exact ((c i).localRing p _).mp h
  · intro t
    let z : L (α.move g y) := ⟨_, α.inverse g y ((c i).base_mem p t)⟩
    obtain ⟨b, a, ⟨u, hu, hunit⟩, he⟩ := o.local_fraction cover hg z
    refine ⟨X.act g b, X.act g a, ?_, ?_⟩
    · have h := (c i).unit_germ p (α.stalkEquiv g y u) (hunit.map _)
      change UnitGerm p.asIdeal (translate X E g u) at h
      rw [hu, translate_base] at h
      exact h
    · have h := congrArg (translate X E g) he
      change translate X E g (translate X E g⁻¹ t * algebraMap R E b) =
        translate X E g (algebraMap R E a) at h
      rw [map_mul, ← translate_mul, mul_inv_cancel, translate_one,
        translate_base, translate_base] at h
      exact h

include α in
theorem embedding [PreirreducibleSpace Y] [IsDomain (E ⊗[K] A)]
    (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (o : OrbitOpen R L O) (ho : (O : Set Y).Nonempty) (i : ι)
    (ext : Product.Extends X L (T i)) : Embedding X (T i) := by
  let Z := α.outside O
  have hZ := α.outside_closed O
  have h := (c i).locus hZ
  refine ⟨fun M hm => Product.chart_family sep cover i ext ⟨M, hm.isPrime⟩,
    (c i).idealOf Z, (c i).proper_ideal_ne_bot hZ (α.outside_proper ho),
    α.stable_on_chart sep cover (α.outside_invariant O) i _ h, ?_⟩
  intro M hm hn
  let p : PrimeSpectrum (T i) := ⟨M, hm.isPrime⟩
  have hm' : ¬∀ g, α.move g ((c i).pt p) ∉ O := fun h' => hn ((h p).mp h')
  obtain ⟨g, hg⟩ := not_forall.mp hm'
  exact α.translated_overlap o cover i p g (not_not.mp hg)

end Action
end
end Char2Atlas
