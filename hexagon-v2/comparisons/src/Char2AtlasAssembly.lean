import Char2AtlasSupplied
import Char2AtlasProductMorphism

/-!
An explicit equalizer calculation for the coordinate maps returned by
the release, with compatibility even for separately chosen field extensions.
-/
namespace Char2Atlas.GivenSheaf
open TopologicalSpace CharTwo CharTwo.AffineGroup CharTwo.Vertex.FRegular
open PhaseTwo.ManuscriptEmbedding (Extension)
open PhaseTwo.ManuscriptEmbedding.Atlas (Splitting)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    {a : P.Cover T} {ψ : P.FMap} {O : Opens Y} {D D' : E →+ E}

omit [∀ i, IsFractionRing (T i) E] in
theorem Cover.inhabited (a : P.Cover T) (i : ι) : (a.dom i : Set Y).Nonempty :=
  let x := ((a.patch i).homeo (a.onto i)).symm ⊥
  ⟨x.val, x.property⟩

/-- Every supplied affine section is a unique chart coordinate. -/
theorem Cover.coord_bijective (a : P.Cover T) (i : ι) :
    Function.Bijective (a.patch i).coord := by
  have h := a.inhabited i
  constructor
  · intro u v huv
    have he := congrArg (P.gen h) huv
    rw [(a.patch i).value, (a.patch i).value] at he
    exact Subtype.ext he
  · intro s
    let c := a.charts i
    have j : c.domain ≤ a.dom i := by
      rintro _ ⟨p, rfl⟩
      exact (((a.patch i).homeo (a.onto i)).symm p).property
    obtain ⟨t, ht⟩ := c.coordEquiv.surjective (restrict j (a.equiv (a.dom i) s))
    refine ⟨t, a.gen_injective h ?_⟩
    exact ((a.patch i).value h t).trans
      (congrArg (fun u : Sec P.stalks c.domain => u.val ⟨c.pt ⊥, c.mem_domain ⊥⟩) ht)

def Cover.Joins (a : P.Cover T) (s : P.obj ⊤) (x : ∀ i, T i) : Prop :=
  ∀ i, P.res (show a.dom i ≤ ⊤ from le_top) s = (a.patch i).coord (x i)

def Cover.Matching (a : P.Cover T) (x : ∀ i, T i) : Prop :=
  ∀ i j, P.res (inf_le_left : a.dom i ⊓ a.dom j ≤ a.dom i) ((a.patch i).coord (x i)) =
    P.res inf_le_right ((a.patch j).coord (x j))

/-- Both input and output are tested by equality on the original open sets. -/
structure Assembles (a : P.Cover T) (ψ : P.FMap) (m : ∀ i, T i →+ T i) : Prop where
  chart : ∀ i t, ψ.app (a.dom i) ((a.patch i).coord t) = (a.patch i).coord (m i t)
  glue : ∀ x : ∀ i, T i, a.Matching x →
    ∃! s : P.obj ⊤, a.Joins s x ∧ ∀ t : P.obj ⊤,
      a.Joins t (fun i => m i (x i)) ↔ t = ψ.app ⊤ s

variable [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {F : G.Flag} {d : F.Data}
    {C : R →+ R} {α : Action X P.stalks} {τ : Operator (Base.rings K R E) 1}
    {o : P.Patch R O} [∀ y, IsLocalRing (P.stalks y)]

theorem Result.assemble [IsDomain R] (h : Result a o d α C D τ ψ)
    (he : Extension C D) (he' : Extension C D') (m : ∀ i, T i →+ T i)
    (hm : ∀ i t, (m i t : E) = D' t) : Assembles a ψ m := by
  have eq (z : E) : D z = D' z := by
    obtain ⟨b, r, hr, hz⟩ := Jacobson.clear_square R z
    apply mul_left_cancel₀ (show algebraMap R E r ≠ 0 from mt IsFractionRing.to_map_eq_zero_iff.mp hr)
    rw [he.clear hz, he'.clear hz]
  have hc (i : ι) (u : T i) :
      ψ.app (a.dom i) ((a.patch i).coord u) = (a.patch i).coord (m i u) := by
    apply a.gen_injective (a.inhabited i)
    rw [h.values, (a.patch i).value, (a.patch i).value, eq]
    exact (hm i u).symm
  refine ⟨hc, fun x hx => ?_⟩
  have cover : ∀ y : (⊤ : Opens Y), ∃ i, y.val ∈ a.dom i := fun y => a.covers y.val
  obtain ⟨s, hs, hu⟩ := P.glue a.dom (fun _ => le_top) cover (fun i => (a.patch i).coord (x i)) hx
  refine ⟨s, ⟨hs, fun t => ?_⟩, fun u h' => hu _ h'.1⟩
  have ht : a.Joins (ψ.app ⊤ s) (fun i => m i (x i)) := by
    intro i
    rw [ψ.natural, hs, hc]
  exact ⟨fun h' => P.local_ext a.dom (fun _ => le_top) cover
    (fun i => (h' i).trans (ht i).symm), fun e => e.symm ▸ ht⟩

theorem Result.from_release [PreirreducibleSpace Y] [IsDomain (E ⊗[K] A)]
    [∀ i, Algebra.FiniteType K (T i)] [∀ i, IsIntegrallyClosed (T i)]
    (h : Result a o d α C D τ ψ) (he : Extension C D) (hs : Splitting d X C)
    (ho : (O : Set Y).Nonempty) (sep : ClosedDiagonal a.charts)
    (hf : ∀ i, Product.HasMap X o.identification (T i)) :
    ∃ m : ∀ i, T i →+ T i, (∀ i, FLinear 1 (m i) ∧ m i 1 = 1) ∧ Assembles a ψ m := by
  obtain ⟨hR, _, hall⟩ := hs.all
  obtain ⟨D', he', _, hu⟩ := hall E
  have test := fun i => α.embedding sep a.cover o.identification.orbitOpen ho i
    (Product.of_map o.identification (representatives a.charts a.cover) (hf i))
  choose m hm using fun i => hu (T i) (test i)
  exact ⟨m, fun i => ⟨(hm i).1, (hm i).2.1⟩,
    h.assemble he he' m fun i => (hm i).2.2.1⟩

end
end Char2Atlas.GivenSheaf
