import Char2AtlasDivisor

/-!
An open orbit identified with an open of Spec R in the common field.
The ring input here is the ordinary description of sections on the
principal opens of Spec R. The release Overlap test is a conclusion.
-/
namespace Char2Atlas
open TopologicalSpace PrimeSpectrum
open PhaseTwo.ManuscriptEmbedding.Atlas (Overlap UnitGerm)
noncomputable section
set_option autoImplicit false

variable {K E Y R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E]
    {L : Y → Subalgebra K E} {T : Subalgebra K E} {O U V : Opens Y}

def RegularBase (R : Type) [CommRing R] [Algebra R E] (L : Y → Subalgebra K E)
    (O : Opens Y) : Prop :=
  ∀ r : R, ∀ y ∈ O, algebraMap R E r ∈ L y

def baseOn (h : RegularBase R L O) (i : V ≤ O) : R →ₐ[K] Sec L V where
  toFun r := ⟨fun _ => algebraMap R E r, locally_const _, fun y => h r y.val (i y.property)⟩
  map_zero' := sec_ext fun _ => map_zero _
  map_one' := sec_ext fun _ => map_one _
  map_add' _ _ := sec_ext fun _ => map_add _ _ _
  map_mul' _ _ := sec_ext fun _ => map_mul _ _ _
  commutes' k := sec_ext fun _ => (IsScalarTower.toAlgHom K R E).commutes k

theorem baseOn_restrict (h : RegularBase R L O) (i : V ≤ O) (j : U ≤ V) (r : R) :
    restrict j (baseOn h i r) = baseOn h (j.trans i) r := rfl

def overBasic {pt : O → PrimeSpectrum R} (emb : Topology.IsOpenEmbedding pt) (b : R) :
    Opens Y :=
  ⟨Subtype.val '' (pt ⁻¹' (basicOpen b : Set (PrimeSpectrum R))),
    O.isOpenEmbedding'.isOpenMap _ ((basicOpen b).isOpen.preimage emb.continuous)⟩

omit [Algebra K R] [Algebra R E] [IsScalarTower K R E] in
theorem overBasic_le {pt : O → PrimeSpectrum R} (emb : Topology.IsOpenEmbedding pt) (b : R) :
    overBasic emb b ≤ O := by
  rintro y ⟨x, _, rfl⟩
  exact x.property

/-- Usual affine-open comparison on the orbit. The localization condition
is asked only when the *whole* principal open lies in the image. -/
structure OrbitOpen (R : Type) [CommRing R] [Algebra K R] [Algebra R E]
    [IsScalarTower K R E] (L : Y → Subalgebra K E) (O : Opens Y) where
  pt : O → PrimeSpectrum R
  emb : Topology.IsOpenEmbedding pt
  regular : RegularBase R L O
  principal : ∀ b : R, (basicOpen b : Set (PrimeSpectrum R)) ⊆ Set.range pt →
    letI := (baseOn regular (overBasic_le emb b)).toRingHom.toAlgebra
    IsLocalization.Away b (Sec L (overBasic emb b))

namespace OrbitOpen
variable (o : OrbitOpen R L O)

theorem basis {y : Y} (ho : y ∈ O) (hu : y ∈ U) :
    ∃ b : R, y ∈ overBasic o.emb b ∧ overBasic o.emb b ≤ U ∧
      (basicOpen b : Set (PrimeSpectrum R)) ⊆ Set.range o.pt := by
  let W : Set O := Subtype.val ⁻¹' (U : Set Y)
  have hW := o.emb.isOpenMap W (U.isOpen.preimage continuous_subtype_val)
  obtain ⟨_, ⟨b, rfl⟩, hb, h⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show o.pt ⟨y, ho⟩ ∈ o.pt '' W from ⟨⟨y, ho⟩, hu, rfl⟩) hW
  refine ⟨b, ⟨⟨y, ho⟩, hb, rfl⟩, ?_, h.trans (Set.image_subset_range _ _)⟩
  rintro x ⟨z, hz, rfl⟩
  obtain ⟨q, hq, he⟩ := h hz
  exact (o.emb.injective he) ▸ (show q.val ∈ U from hq)

/-- The orbit gives a basis of opens whose sections are localizations of R. -/
theorem present {y : Y} (ho : y ∈ O) (hu : y ∈ U) (s : Sec L U) :
    ∃ (W : Opens Y) (_ : y ∈ W) (i : W ≤ U) (j : W ≤ O) (a b : R),
      IsUnit (baseOn o.regular j b) ∧ restrict i s * baseOn o.regular j b = baseOn o.regular j a := by
  obtain ⟨f, hf, hi, him⟩ := o.basis ho hu
  let j := overBasic_le o.emb f
  let := (baseOn o.regular j).toRingHom.toAlgebra
  let : IsLocalization.Away f (Sec L (overBasic o.emb f)) := o.principal f him
  obtain ⟨n, a, he⟩ := IsLocalization.Away.surj f (restrict hi s)
  have hunit := IsLocalization.Away.algebraMap_pow_isUnit (S := Sec L (overBasic o.emb f)) f n
  rw [← map_pow] at hunit he
  exact ⟨overBasic o.emb f, hf, hi, j, a, f ^ n, hunit, he⟩

include o in
theorem overlap [∀ y, IsLocalRing (L y)] [IsFractionRing T E]
    (c : Affine L T) (p : PrimeSpectrum T) (ho : c.pt p ∈ O) :
    Overlap R p.asIdeal := by
  refine ⟨fun r => (c.localRing p _).mp (o.regular r _ ho), ?_⟩
  intro t
  obtain ⟨W, hw, i, j, a, b, hb, ht⟩ := o.present ho (c.mem_domain p) (c.coordEquiv t)
  have hu := hb.map (germ L ⟨c.pt p, hw⟩)
  have hne := IsLocalRing.notMem_maximalIdeal.mpr hu
  have hreg := o.regular b _ ho
  obtain ⟨v, u, hv, he⟩ := (c.localRing p _).mp hreg
  refine ⟨b, a, ⟨v, u, hv, he, ?_⟩, congrArg (fun s : Sec L W => s.val ⟨c.pt p, hw⟩) ht⟩
  exact fun h => hne (((c.marked p).satisfies hv he).choose_spec.mpr h)

end OrbitOpen
end
end Char2Atlas
