import Char2AtlasOrbitClosure
import Char2AtlasGlobal

/-!
Pass from the tested affine quotient rings to the stalks of reduced
orbit closures. Define the ideal at a point intrinsically using sections.
-/
namespace Char2Atlas
open TopologicalSpace
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding.Atlas (Embedding Closures ClosedStable)
open scoped nonZeroDivisors
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    {L : Y → Subalgebra K E} {T : ι → Subalgebra K E} {B : Subalgebra K E}
    {Z : Set Y} [∀ y, IsLocalRing (L y)]

def germIdeal (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)] (Z : Set Y) (y : Y) :
    Ideal (L y) :=
  Ideal.span {a | ∃ (U : Opens Y) (hy : y ∈ U) (s : Sec L U),
    s ∈ vanishing L Z U ∧ germ L ⟨y, hy⟩ s = a}

theorem Affine.germIdeal_eq [IsFractionRing B E] (c : Affine L B)
    (hZ : IsClosed Z) (p : PrimeSpectrum B) :
    germIdeal L Z (c.pt p) =
      (c.idealOf Z).map (Subalgebra.inclusion (c.le_at (c.mem_domain p))).toRingHom := by
  let i := (Subalgebra.inclusion (c.le_at (c.mem_domain p))).toRingHom
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨U, hp, s, hs, rfl⟩
    obtain ⟨b, a, hb, he, ha⟩ := c.localized_of_vanishing (c.radical Z) (c.locus hZ) hs p hp
    have hu : IsUnit (i b) :=
      IsLocalRing.notMem_maximalIdeal.mp (mt ((c.marked p).base b).choose_spec.mp hb)
    have eq : germ L ⟨c.pt p, hp⟩ s * i b = i a := Subtype.ext he
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have hm : i a ∈ (c.idealOf Z).map i := Ideal.mem_map_of_mem i ha
    have hh := ((c.idealOf Z).map i).mul_mem_right w hm
    rw [← eq, mul_assoc, hw, mul_one] at hh
    exact hh
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change i a ∈ germIdeal L Z (c.pt p)
    apply Ideal.subset_span
    exact ⟨c.domain, c.mem_domain p, c.coordEquiv a,
      (c.vanishing_chart (c.radical Z) (c.locus hZ) a).mpr ha, rfl⟩

theorem quotient_normal {S P : Type} [CommRing S] [CommRing P] [Algebra S P]
    (p J : Ideal S) [p.IsPrime] [J.IsPrime] [IsLocalization.AtPrime P p]
    [IsIntegrallyClosed (S ⧸ J)] (h : J ≤ p) :
    IsDomain (P ⧸ J.map (algebraMap S P)) ∧ IsIntegrallyClosed (P ⧸ J.map (algebraMap S P)) := by
  have hm : Algebra.algebraMapSubmonoid (S ⧸ J) p.primeCompl ≤ (S ⧸ J)⁰ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun he => hx (h ((Ideal.Quotient.eq_zero_iff_mem).mp he))
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors _ hm,
    isIntegrallyClosed_of_isLocalization _ _ hm⟩

def NormalAlong (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)] (Z : Set Y) : Prop :=
  ∀ y ∈ Z, IsDomain (L y ⧸ germIdeal L Z y) ∧ IsIntegrallyClosed (L y ⧸ germIdeal L Z y)

theorem Affine.normal [IsFractionRing B E] (c : Affine L B)
    (hZ : IsClosed Z) (p : PrimeSpectrum B) (hp : c.pt p ∈ Z)
    [(c.idealOf Z).IsPrime] [IsIntegrallyClosed (B ⧸ c.idealOf Z)] :
    IsDomain (L (c.pt p) ⧸ germIdeal L Z (c.pt p)) ∧
      IsIntegrallyClosed (L (c.pt p) ⧸ germIdeal L Z (c.pt p)) := by
  obtain ⟨_, ha, ht, hl, _, _⟩ := c.marked p
  have he : algebraMap B (L (c.pt p)) =
      (Subalgebra.inclusion (c.le_at (c.mem_domain p))).toRingHom :=
    RingHom.ext fun x => Subtype.ext (IsScalarTower.algebraMap_apply B (L (c.pt p)) E x).symm
  rw [c.germIdeal_eq hZ, ← he]
  exact quotient_normal _ _ ((c.locus hZ p).mp hp)

namespace Action
variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [PreirreducibleSpace Y] [∀ i, IsFractionRing (T i) E]
    [∀ i, Algebra.FiniteType K (T i)] [hic : ∀ i, IsIntegrallyClosed (T i)]
    {c : ∀ i, Affine L (T i)} (α : Action X L)

theorem normal_of_invariant (h : Closures X) (sep : ClosedDiagonal c)
    (cover : ∀ y, ∃ i, y ∈ (c i).domain) (test : ∀ i, Embedding X (T i))
    (hZ : IsClosed Z) (hir : IsIrreducible Z) (hinv : α.Invariant ⊤ Z) : NormalAlong L Z := by
  intro y hy
  obtain ⟨i, p, rfl⟩ := cover y
  let J := (c i).idealOf Z
  have hj : J.IsPrime := (c i).prime hir ⟨_, hy, (c i).mem_domain p⟩
  obtain ⟨_, _, hall⟩ := h
  have hn : IsIntegrallyClosed ((T i) ⧸ J) := by
    refine @hall E _ _ _ _ _ (T i) _ _ (hic i) (test i) ((T i) ⧸ J) _ _ _
      (Ideal.Quotient.mkₐ K J) Ideal.Quotient.mk_surjective ?_
    change ClosedStable X ⊤ (RingHom.ker (Ideal.Quotient.mk J))
    rw [Ideal.mk_ker]
    exact α.stable_on_chart sep cover hinv i J ((c i).locus hZ)
  exact (c i).normal hZ p hy

theorem normal_orbitClosure [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
    (h : Closures X) (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (test : ∀ i, Embedding X (T i)) (y : Y) : NormalAlong L (α.orbitClosure y) :=
  α.normal_of_invariant h sep cover test isClosed_closure
    (α.orbit_irreducible red sep cover test y).closure (α.orbitClosure_invariant y)

end Action
end
end Char2Atlas
