import FrobBridgeIdeal
import FrobBridgeAtlas
import Char2AtlasReducedSections

/-! The categorical ideal agrees with all three given tests: units on
neighborhoods, the kernel of reduction, and localizations on the charts. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas Space
noncomputable section
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [CharP K 2] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {U : Opens Y} {Z : Set Y}
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : P.Cover T)

theorem atlas_ideal [∀ y, IsLocalRing (L y)] (r : Representatives L) (Z : Set Y)
    (U : Opens Y) : (atlas L r).ideal Z U = vanishing L Z U := rfl

theorem atlas_stable [∀ y, IsLocalRing (L y)] (r : Representatives L) (σ : Operator L 1)
    (Z : Set Y) : Stable (operatorEquiv r σ) Z ↔ Preserves σ Z := Iff.rfl

theorem supplied_vanishing (Z : Set Y) (s : P.obj U) :
    letI := local_of_cover a.charts a.cover
    s ∈ (supplied a).ideal Z U ↔ a.equiv U s ∈ vanishing P.stalks Z U := by
  let := local_of_cover a.charts a.cover
  exact (Space.mem_ideal (X := supplied a) (U := U) (Z := Z) (s := s)).trans
    (mem_vanishing (Z := Z) (s := a.equiv U s)).symm

theorem supplied_ideal (Z : Set Y) (s : P.obj U) :
    s ∈ (supplied a).ideal Z U ↔ GivenSheaf.Vanishes Z s := by
  let := local_of_cover a.charts a.cover
  exact (supplied_vanishing a Z s).trans (a.vanishes_iff Z s).symm

theorem supplied_kernel (Z : Set Y) (s : P.obj U) :
    letI := local_of_cover a.charts a.cover
    s ∈ (supplied a).ideal Z U ↔ Reduced.reduce P.stalks Z U (a.equiv U s) = 0 := by
  let := local_of_cover a.charts a.cover
  rw [← RingHom.mem_ker, Reduced.kernel (representatives a.charts a.cover)]
  exact supplied_vanishing a Z s

theorem supplied_local (hz : IsClosed Z) (i : ι) (h : U ≤ (a.charts i).domain) (s : P.obj U) :
    s ∈ (supplied a).ideal Z U ↔
      ∀ (p : PrimeSpectrum (T i)) (hp : (a.charts i).pt p ∈ U),
        LocalIdeal p.asIdeal ((a.charts i).idealOf Z) ((a.equiv U s).val ⟨_,hp⟩) := by
  let := local_of_cover a.charts a.cover
  let c := a.charts i
  exact (supplied_vanishing a Z s).trans
    (c.vanishing_iff_localized (c.radical Z) (c.locus hz) h (a.equiv U s))

theorem supplied_stable (ψ : P.FMap) (Z : Set Y) :
    Stable (givenEquiv a ψ) Z ↔ ψ.Stable Z := by
  constructor
  · intro h V s hs
    exact (supplied_ideal a Z _).mp (h V s ((supplied_ideal a Z s).mpr hs))
  · intro h V s hs
    exact (supplied_ideal a Z _).mpr (h V s ((supplied_ideal a Z s).mp hs))

theorem supplied_factor (ψ : P.FMap) (Z : Set Y) :
    let X := supplied a
    ψ.Stable Z ↔ ∃! l : (push X.absolute).obj (X.idealModule Z) ⟶ X.idealModule Z,
      (push X.absolute).map (X.inclusion Z) ≫ givenEquiv a ψ = l ≫ X.inclusion Z :=
  (supplied_stable a ψ Z).symm.trans (stable_iff _ _)

#print axioms atlas_ideal
#print axioms atlas_stable
#print axioms supplied_vanishing
#print axioms supplied_ideal
#print axioms supplied_kernel
#print axioms supplied_local
#print axioms supplied_stable
#print axioms supplied_factor

end
end FrobBridge
