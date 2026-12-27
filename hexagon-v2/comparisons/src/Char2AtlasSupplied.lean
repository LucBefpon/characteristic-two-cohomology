import Char2AtlasSheafCanonical
import Char2AtlasGeometry

/-!
The splitting in the independently given sheaf. Compatibility is expressed
without referring to any of the test ideals in the release. A competing
map need only take the prescribed values on the original coordinate ring.
-/
namespace Char2Atlas.GivenSheaf
open TopologicalSpace CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical)
open PhaseTwo.ManuscriptEmbedding.Atlas (Splitting)
noncomputable section
set_option autoImplicit false

variable {K E Y ι R A : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {O : Opens Y} {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : P.Cover T)
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {F : G.Flag} {d : F.Data}
    {D : E →+ E} {C : R →+ R} {τ : Operator (Base.rings K R E) 1}
    {α : Action X P.stalks} {σ : Operator P.stalks 1}

section Comparison
variable [∀ y, IsLocalRing (P.stalks y)]

theorem Cover.stable_iff (σ : Operator P.stalks 1) (Z : Set Y) :
    (a.transfer σ).Stable Z ↔ Preserves σ Z := by
  refine ⟨?_, a.stable σ Z⟩
  intro h U t ht
  obtain ⟨s, rfl⟩ := (a.equiv U).surjective t
  rw [← a.transfer_apply, ← a.vanishes_iff]
  exact h _ _ ((a.vanishes_iff Z s).mpr ht)

structure Result (a : P.Cover T) (o : P.Patch R O) (d : F.Data) (α : Action X P.stalks)
    (C : R →+ R) (D : E →+ E) (τ : Operator (Base.rings K R E) 1) (ψ : P.FMap) : Prop where
  canonical : a.Canonical α d ψ
  retract : ∀ U (s : P.obj U), ψ.app U (s ^ 2) = s
  values : ∀ (U : Opens Y) (h : (U : Set Y).Nonempty) (s : P.obj U), P.gen h (ψ.app U s) = D (P.gen h s)
  base : ∀ r, ψ.app O (o.coord r) = o.coord (C r)
  unique : ∀ ψ' : P.FMap, (∀ r, ψ'.app O (o.coord r) = o.coord (C r)) → ψ' = ψ
  extendsOn : ∀ U (i : U ≤ O) (s : Sec (Base.rings K R E) (o.identification.image i)),
    ψ.app U ((a.equiv U).symm (o.identification.pull i s)) =
      (a.equiv U).symm (o.identification.pull i (τ.app _ s))
  group : ∀ Z, IsClosed Z → α.Invariant ⊤ Z → ψ.Stable Z
  borel : ∀ Z, PrimeDivisor Z → α.Invariant F.plus Z → ψ.Stable Z
  quotient : ∀ Z, ψ.Stable Z ↔
    ∃! υ : Reduced.Splitting P.stalks Z, υ.Induced (a.realize ψ)

theorem Cover.result [PreirreducibleSpace Y] (o : P.Patch R O) (ho : (O : Set Y).Nonempty)
    (hc : Compatible d C D τ o.identification α σ) :
    Result a o d α C D τ (a.transfer σ) := by
  have hb (r : R) : (a.transfer σ).app O (o.coord r) = o.coord (C r) := by
    apply (a.equiv O).injective
    rw [a.transfer_apply, a.coords, hc.base, a.coords]
  refine ⟨a.canonical α hc.canonical, ?_, ?_, hb, fun ψ h =>
    a.unique o ho σ ψ (fun r => (h r).trans (hb r).symm), ?_,
    fun Z hz ha => a.stable σ Z (hc.group Z hz ha),
    fun Z hz ha => a.stable σ Z (hc.borel Z hz ha), ?_⟩
  · intro U s
    apply (a.equiv U).injective
    rw [a.transfer_apply, map_pow, hc.retract]
  · rintro U ⟨x, hx⟩ s
    exact (congrArg (fun t : Sec P.stalks U => t.val ⟨x, hx⟩)
      (a.transfer_apply σ s)).trans (hc.values U _ ⟨x, hx⟩)
  · intro U i s
    apply (a.equiv U).injective
    rw [a.transfer_apply, AlgEquiv.apply_symm_apply, hc.extendsOn, AlgEquiv.apply_symm_apply]
  · intro Z
    have he : a.realize (a.transfer σ) = σ := by
      apply o.identification.orbitOpen.unique ho
      intro r
      rw [← a.coords o, a.realize_apply, a.transfer_apply]
    rw [he, a.stable_iff, hc.quotient]

end Comparison

end
end Char2Atlas.GivenSheaf
