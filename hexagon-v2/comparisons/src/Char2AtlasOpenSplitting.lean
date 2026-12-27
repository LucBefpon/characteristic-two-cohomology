import Char2AtlasOpenOperator

/-! Canonical splittings and reduced subschemes on every invariant open. -/
namespace Char2Atlas
open TopologicalSpace CharTwo CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K E Y A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {F : G.Flag} {d : F.Data}
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {L : Y → Subalgebra K E} {W O : Opens Y} {D : E →+ E}
    {α : Action X L} {σ : Operator L 1}

theorem Action.Canonical.onOpen (hk : α.Canonical d σ)
    (hv : ∀ U (s : Sec L U) (x : U), (σ.app U s).val x = D (s.val x))
    (h : α.Invariant ⊤ (W : Set Y)) :
    (α.onOpen h).Canonical d ((openId L W).transport σ) := by
  let o := openId L W
  let β := α.onOpen h
  have hv' := o.transport_values hv
  have hconj (g : G.Point K) (U : Opens W) (i : U ≤ ⊤) (t : Sec L (o.image i)) :
      β.conjugateAt g (o.transport σ) U (o.pull i t) =
        o.pull i (α.conjugateAt g σ (o.image i) t) := by
    apply sec_ext
    intro x
    rw [β.conjugate_value g hv', o.pull_apply, o.pull_apply, α.conjugate_value g hv]
  change β.Canonical d (o.transport σ)
  refine ⟨o.transport_normalized hk.one, ?_, ?_⟩
  · intro t U s
    obtain ⟨s, rfl⟩ := (o.pull (show U ≤ ⊤ from le_top)).surjective s
    rw [hconj, hk.torus, o.transported]
  · intro a ha r
    obtain ⟨V, hV⟩ := hk.root a ha r
    refine ⟨o.transport V, fun t U s => ?_⟩
    obtain ⟨s, rfl⟩ := (o.pull (show U ≤ ⊤ from le_top)).surjective s
    rw [hconj, hV, map_add, ← map_smul, o.transported, o.transported]

variable [∀ y, IsLocalRing (L y)]

structure OpenSplitting (d : F.Data) (α : Action X L) (σ : Operator L 1) : Prop where
  canonical : α.Canonical d σ
  retract : ∀ U (s : Sec L U), σ.app U (s ^ 2) = s
  group : ∀ Z, IsClosed Z → α.Invariant ⊤ Z → Preserves σ Z
  borel : ∀ Z, PrimeDivisor Z → α.Invariant F.plus Z → Preserves σ Z
  quotient : ∀ Z, Preserves σ Z ↔ ∃! υ : Reduced.Splitting L Z, υ.Induced σ

theorem Compatible.onOpen [PreirreducibleSpace Y]
    {C : R →+ R} {τ : Operator (Base.rings K R E) 1}
    {o : Identification L (Base.rings K R E) O}
    (hc : Compatible d C D τ o α σ) (rep : Representatives L)
    (h : α.Invariant ⊤ (W : Set Y)) :
    OpenSplitting d (α.onOpen h) ((openId L W).transport σ) := by
  have hk := hc.canonical.onOpen hc.values h
  refine ⟨hk, fun _ s => Operator.retraction _ hk.one s, ?_, ?_,
    fun _ => Reduced.preserves_iff (open_representatives rep W) hk.one⟩
  · intro Z hz hs
    exact open_preserves hz (hc.group _ isClosed_closure (α.ambient_invariant h hs))
  · intro Z hz hs
    exact open_preserves hz.closed (hc.borel _ hz.ambient (α.ambient_invariant h hs))

end
end Char2Atlas
