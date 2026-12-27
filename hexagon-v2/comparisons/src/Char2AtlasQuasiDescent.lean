import Char2AtlasQuasiAffine
import Char2AtlasSheafAction
import Char2AtlasSuppliedDescent

/-! Application with a quasi-affine open, known global functions and
a regular action on each product chart. The test on the open concerns
only invertibility of global functions at ordinary closed points. -/
namespace Char2Atlas.GivenSheaf
open TopologicalSpace PrimeSpectrum CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (translate_base)
open PhaseTwo.ManuscriptEmbedding.Atlas (some_closed)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K R A E B Y ι : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [Field E] [Algebra K E] [CommRing B] [Algebra K B] [Algebra B E] [TopologicalSpace Y]
    {O : Opens Y} {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {F : G.Flag} {d : F.Data}
    {red : G.Reductive} {C : R →+ R}

def UnitNear (P : GivenSheaf K E Y) {U : Opens Y} (s : P.obj U) (y : Y) : Prop :=
  ∃ (W : Opens Y) (_ : y ∈ W) (i : W ≤ U), IsUnit (P.res i s)

def HasPullback (P : GivenSheaf K E Y) {Q Z : Type} [Field Q] [Algebra K Q]
    [TopologicalSpace Z] (M : Z → Subalgebra K Q) (f : Z → Y) : Prop :=
  ∃ (hf : Continuous f) (pull : ∀ U : Opens Y, P.obj U →ₐ[K] Sec M (preimage hf U)),
    (∀ {U V} (j : V ≤ U) (s : P.obj U),
      restrict (preimage_le hf j) (pull U s) = pull V (P.res j s)) ∧
    ∀ (U : Opens Y) x (h : f x ∈ U) (s : P.obj U),
      IsUnit (germ M ⟨x, h⟩ (pull U s)) → P.UnitNear s (f x)

def MatchesAtClosed (X : G.AlgebraAction R) (a : P.Cover T) (e : R ≃ₐ[K] P.obj O)
    (i : ι) (f : PrimeSpectrum (T i ⊗[K] A) → Y) : Prop :=
  ∀ p : PrimeSpectrum (T i), p.asIdeal.IsMaximal → (a.charts i).pt p ∈ O → ∀ g : G.Point K,
    f (Product.over p g) ∈ O ∧ ∀ r : R, P.UnitNear (e r) (f (Product.over p g)) ↔
      P.UnitNear (e (X.act g r)) ((a.charts i).pt p)

variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] [PreirreducibleSpace Y]
    [∀ i, Algebra.FiniteType K (T i)] [∀ i, IsIntegrallyClosed (T i)]

set_option maxHeartbeats 620000 in
/-- No open embedding into Spec R, R-algebra structure on the function field,
or action on Y is required separately. The same C works for all such data. -/
theorem All.on_quasiAffine (h : All red d X C) (a : P.Cover T) (c : P.Patch B O)
    (ho : (O : Set Y).Nonempty) (e : R ≃ₐ[K] P.obj O) :
    let := local_of_cover a.charts a.cover
    let := productDomain red E
    let : ∀ i, IsDomain (T i ⊗[K] A) := fun i => Product.chartDomain (T i) A
    ClosedDiagonal a.charts → ∀ f : ∀ i, PrimeSpectrum (T i ⊗[K] A) → Y,
    (∀ i, P.HasPullback (Product.source (T i) A) (f i)) →
    (∀ i, MatchesAtClosed X a e i (f i)) →
      let k := (P.gen ho).comp e.toAlgHom
      let := k.toRingHom.toAlgebra
      let : IsScalarTower K R E := IsScalarTower.of_algebraMap_eq fun t => (k.commutes t).symm
      let hv : ∀ u : (O : Set Y).Nonempty, ∀ r : R, P.gen u (e r) = algebraMap R E r :=
        fun _ _ => rfl
      let := a.quasiAffine_fraction e c hv ho
      let o := a.quasiAffine e c hv
      ∃ α : Action X P.stalks, (∀ β : Action X P.stalks, β = α) ∧
        (∀ i p g, f i (Product.over p g) = α.move g ((a.charts i).pt p)) ∧
        (∃ hs : α.Invariant ⊤ (O : Set Y), ∀ (g : G.Point K) (r : R),
          a.pullTo α g (V := O) (U := O) (fun _ hy => hs g (Subgroup.mem_top _) hy) (e r) =
            e (X.act g r)) ∧
        ∃ (D : E →+ E) (τ : Operator (Base.rings K R E) 1) (ψ : P.FMap),
          Result a o d α C D τ ψ ∧ (∀ r, ψ.app O (e r) = e (C r)) ∧
            ∃ m : ∀ i, T i →+ T i, (∀ i, Vertex.FRegular.FLinear 1 (m i) ∧ m i 1 = 1) ∧
              Assembles a ψ m := by
  intro hloc hprod hchart sep f pullback matchesAt k alg tower hv frac o
  have build (i : ι) : ∃ m : RingedMap P.stalks (Product.source (T i) A), m.pt = f i ∧
      m.Agrees o.identification (Product.intoField (T i) A) (Product.rational X E) := by
    obtain ⟨hf, pull, nat, loc⟩ := pullback i
    let m := a.morphism (M := Product.source (T i) A) (f := f i) hf pull nat loc
    refine ⟨m, rfl, Product.agreement_of_closed_points o.identification ho (a.charts i) m red ?_⟩
    intro p hm hp g
    obtain ⟨hy, hu⟩ := matchesAt i p hm hp g
    refine ⟨hy, PrimeSpectrum.ext ?_⟩
    ext r
    apply not_iff_not.mp
    exact (a.avoids e ⟨_, hy⟩ r).trans
      ((hu r).trans (a.avoids e ⟨_, hp⟩ (X.act g r)).symm)
  choose m he hg using build
  obtain ⟨D, _, _, τ, _, _, _, applyAll⟩ := h E
  obtain ⟨α, ha, ψ, hr, hm⟩ := applyAll Y ι P T a O o ho sep (fun i => ⟨m i, hg i⟩)
  have hs : ∀ i p g, f i (Product.over p g) = α.move g ((a.charts i).pt p) :=
    fun i p g => by rw [← he i]; exact α.specializes o.identification sep a.cover i (hg i) p g
  refine ⟨α, ha, hs, ?_, D, τ, ψ, hr, hr.base, hm⟩
  have hi : α.Invariant ⊤ (O : Set Y) := by
    intro g _ y hy
    obtain ⟨i, p, rfl⟩ := a.cover y
    obtain ⟨b, hb, hsub⟩ := (a.charts i).smaller hy
    obtain ⟨M, hM, hle, havoid⟩ := some_closed p.isPrime hb
    let q : PrimeSpectrum (T i) := ⟨M, hM.isPrime⟩
    have hm := (matchesAt i q hM (hsub ((a.charts i).mem_basic.mpr havoid)) g).1
    rw [hs] at hm
    exact ((le_iff_specializes p q).mp hle).mem_open
      (O.isOpen.preimage ((α.cont g).comp (a.charts i).emb.continuous)) hm
  refine ⟨hi, fun g r => ?_⟩
  apply (a.equiv O).injective
  rw [a.pullTo_apply]
  exact sec_ext fun _ => translate_base (X := X) (E := E) g r

end
end Char2Atlas.GivenSheaf
