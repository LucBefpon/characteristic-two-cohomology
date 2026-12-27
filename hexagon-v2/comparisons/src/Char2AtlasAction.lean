import Char2AtlasDiagonal
import Char2AtlasDescent

/-!
Transport actual stable subsets to the release ClosedStable predicate.
The point action is a right action, as in CharTwo/AffineAction.lean.
Its pullback on function fields is the given left action on functions.
-/
namespace Char2Atlas
open TopologicalSpace PrimeSpectrum
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding
open PhaseTwo.ManuscriptEmbedding.Atlas (Defined ClosedStable Vanish vanish_iff)
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {L : Y → Subalgebra K E} {T : ι → Subalgebra K E} {Z : Set Y}

namespace Affine
variable {B : Subalgebra K E} (c : Affine L B)

def idealOf (Z : Set Y) : Ideal B := vanishingIdeal (c.pt ⁻¹' Z)

theorem radical (Z : Set Y) : (c.idealOf Z).IsRadical := isRadical_vanishingIdeal _

theorem locus (hZ : IsClosed Z) (p : PrimeSpectrum B) :
    c.pt p ∈ Z ↔ c.idealOf Z ≤ p.asIdeal := by
  change p ∈ c.pt ⁻¹' Z ↔ p ∈ zeroLocus (c.idealOf Z : Set B)
  rw [idealOf, zeroLocus_vanishingIdeal_eq_closure, (hZ.preimage c.emb.continuous).closure_eq]

end Affine

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

/-- Point homeomorphisms and regular pullback of germs. No tensor-family,
closed-point, overlap, ideal preservation or splitting test occurs here. -/
structure Action (X : G.AlgebraAction R) (L : Y → Subalgebra K E) where
  move : G.Point K → Y → Y
  cont : ∀ g, Continuous (move g)
  one : ∀ y, move 1 y = y
  mul : ∀ g h y, move (g * h) y = move h (move g y)
  pull : ∀ g y z, z ∈ L (move g y) → translate X E g z ∈ L y

namespace Action
variable (α : Action X L) {H : Subgroup (G.Point K)}

theorem undo (g : G.Point K) (y : Y) : α.move g⁻¹ (α.move g y) = y := by
  rw [← α.mul, mul_inv_cancel, α.one]

theorem back (g : G.Point K) (y : Y) : α.move g (α.move g⁻¹ y) = y := by
  rw [← α.mul, inv_mul_cancel, α.one]

theorem inverse (g : G.Point K) (y : Y) {z : E} (hz : z ∈ L y) :
    translate X E g⁻¹ z ∈ L (α.move g y) :=
  α.pull _ _ _ (by rw [α.undo]; exact hz)

theorem regular_iff (g : G.Point K) (y : Y) (z : E) :
    translate X E g z ∈ L y ↔ z ∈ L (α.move g y) := by
  refine ⟨fun h => ?_, α.pull g y z⟩
  have hh := α.inverse g y h
  rw [← ChartModel.translate_mul, inv_mul_cancel, ChartModel.translate_one] at hh
  exact hh

def stalkEquiv (g : G.Point K) (y : Y) : L (α.move g y) ≃ₐ[K] L y where
  toFun z := ⟨_, α.pull g y z z.property⟩
  invFun z := ⟨_, α.inverse g y z.property⟩
  left_inv z := Subtype.ext (show translate X E g⁻¹ (translate X E g z) = z by
    rw [← ChartModel.translate_mul, inv_mul_cancel, ChartModel.translate_one])
  right_inv z := Subtype.ext (show translate X E g (translate X E g⁻¹ z) = z by
    rw [← ChartModel.translate_mul, mul_inv_cancel, ChartModel.translate_one])
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' k := Subtype.ext ((translate X E g).commutes k)

def Invariant (H : Subgroup (G.Point K)) (Z : Set Y) : Prop :=
  ∀ g ∈ H, Set.MapsTo (α.move g) Z Z

theorem invariant_compl (h : α.Invariant H Z) : α.Invariant H Zᶜ := by
  intro g hg y hy he
  exact hy (α.undo g y ▸ h g⁻¹ (H.inv_mem hg) he)

variable [∀ y, IsLocalRing (L y)]

theorem pull_zero (g : G.Point K) (y : Y) {z : E}
    (h : z ∈ idealSet (IsLocalRing.maximalIdeal (L (α.move g y)))) :
    translate X E g z ∈ idealSet (IsLocalRing.maximalIdeal (L y)) := by
  obtain ⟨hz, hn⟩ := h
  let t : L (α.move g y) := ⟨z, hz⟩
  refine ⟨α.pull g y z hz, ?_⟩
  change α.stalkEquiv g y t ∈ IsLocalRing.maximalIdeal (L y)
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hv := hu.map (α.stalkEquiv g y).symm
  rw [AlgEquiv.symm_apply_apply] at hv
  exact (IsLocalRing.notMem_maximalIdeal.mpr hv) hn

variable [PreirreducibleSpace Y] [∀ i, IsFractionRing (T i) E] {c : ∀ i, Affine L (T i)}

theorem defined_iff (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (i : ι) (p : PrimeSpectrum (T i)) (g : G.Point K) :
    Defined (translate X E g) p.asIdeal ↔ α.move g ((c i).pt p) ∈ (c i).domain := by
  rw [sep.chart_iff cover]
  constructor
  · intro h t ht
    exact (α.regular_iff _ _ _).mp (((c i).localRing p _).mpr (h ⟨t, ht⟩))
  · intro h t
    exact ((c i).localRing p _).mp (α.pull _ _ _ (h t.property))

/-- Separatedness, rather than a premise on rational translations defined
in a chart, identifies the actual translated point in that chart. -/
theorem stable_on_chart (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (h : α.Invariant H Z) (i : ι) (J : Ideal (T i))
    (locus : ∀ p, (c i).pt p ∈ Z ↔ J ≤ p.asIdeal) : ClosedStable X H J := by
  intro g hg M hm hj hd z hz
  let p : PrimeSpectrum (T i) := ⟨M, hm.isPrime⟩
  obtain ⟨q, hq⟩ := (α.defined_iff sep cover i p g).mp hd
  have hZ := h g hg ((locus p).mpr hj)
  rw [← hq] at hZ
  have hmem := (locus q).mp hZ hz
  apply (vanish_iff ((c i).marked p)).mpr
  apply α.pull_zero g ((c i).pt p)
  rw [← hq]
  exact ((c i).marked q).base z |>.imp fun _ hh => hh.mpr hmem

theorem tested_group (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (hZ : IsClosed Z) (h : α.Invariant ⊤ Z) : Tested d X c Z := by
  intro y _
  obtain ⟨i, hi⟩ := cover y
  have he := (c i).locus hZ
  exact ⟨i, hi, (c i).idealOf Z,
    .inl ⟨(c i).radical Z, α.stable_on_chart sep cover h i _ he⟩, he⟩

end Action
end
end Char2Atlas
