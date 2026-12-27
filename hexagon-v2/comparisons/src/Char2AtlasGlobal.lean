import Char2AtlasBound
import Char2AtlasDescent
import PhaseTwo.ManuscriptAtlasOrbits

/-!
A sheaf retraction along *any* effective Cartier divisor on a compact
covered space, deduced from the release's uniform affine criterion.
-/
namespace Char2Atlas
open TopologicalSpace
open CharTwo CharTwo.AffineGroup CharTwo.Vertex.FRegular
open PhaseTwo.ManuscriptEmbedding.Atlas (Embedding Global)
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    {L : Y → Subalgebra K E} {I : ∀ y, Ideal (L y)} {e : ℕ} {D : E →+ E}

/-- An O-linear retraction F^e_* O(Div) → O with the twist in the scalar action
written out. The inclusion O → O(Div) is the actual inclusion of functions. -/
structure StableRetraction (I : ∀ y, Ideal (L y)) (e : ℕ) where
  app : ∀ U : Opens Y, Tw I U →+ Sec L U
  natural : ∀ {U V : Opens Y} (i : V ≤ U) (s : Tw I U),
    restrict i (app U s) = app V (twRestrict i s)
  linear : ∀ (U : Opens Y) (a : Sec L U) (s : Tw I U),
    app U ((a ^ (2 ^ e)) • s) = a * app U s
  split : ∀ (U : Opens Y) (a : Sec L U), app U (inclusion I U (a ^ (2 ^ e))) = a

def stableRetraction (hd : FLinear e D) (ho : D 1 = 1)
    (hr : ∀ y, ∀ z ∈ poles I y, D z ∈ L y) : StableRetraction I e where
  app U := {
    toFun f := ⟨fun x => D (f.val x), (tw_locally f).map D, fun x => hr _ _ (tw_mem f x)⟩
    map_zero' := sec_ext fun _ => map_zero D
    map_add' := fun _ _ => sec_ext fun _ => map_add D _ _ }
  natural _ _ := rfl
  linear U a f := by
    apply sec_ext
    intro x
    change D ((a ^ (2 ^ e) : Sec L U).val x * f.val x) = a.val x * D (f.val x)
    rw [Subalgebra.coe_pow, Pi.pow_apply, hd]
  split U a := by
    apply sec_ext
    intro x
    change D ((a ^ (2 ^ e) : Sec L U).val x) = a.val x
    rw [Subalgebra.coe_pow, Pi.pow_apply]
    simpa only [mul_one, ho] using hd (a.val x) 1

theorem Affine.pole_regular {T : Subalgebra K E} (c : Affine L T)
    (hd : FLinear e D) {r : T} (hn : r ≠ 0)
    (ht : ∀ a ∈ T, D (a / (r : E)) ∈ T) (p : PrimeSpectrum T)
    {z : E} (hz : (r : E) * z ∈ L (c.pt p)) : D z ∈ L (c.pt p) := by
  obtain ⟨b, a, hb, he⟩ := (c.localRing p _).mp hz
  have hr : (r : E) ≠ 0 := fun h => hn (Subtype.ext h)
  have h : z * (b : E) = (a : E) / r :=
    (eq_div_iff hr).mpr (by rw [mul_comm _ (r : E), ← mul_assoc, he])
  let u := b ^ (2 ^ e - 1) * a
  have harg : (b : E) ^ (2 ^ e) * z = (u : E) / r := by
    rw [clear_power h e, ← mul_div_assoc]
    unfold u
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
  refine (c.localRing p _).mpr ⟨b, ⟨_, ht _ u.property⟩, hb, ?_⟩
  change D z * (b : E) = D ((u : E) / r)
  rw [mul_comm, ← hd, harg]

/-- This criterion quantifies over actual locally principal ideals, even when
the given charts do not themselves trivialize the associated line bundle. -/
def CartierRetractions (L : Y → Subalgebra K E) : Prop :=
  ∀ I : ∀ y, Ideal (L y), EffectiveCartier I →
    ∃ e : ℕ, 0 < e ∧ Nonempty (StableRetraction I e)

theorem glue_global [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [CompactSpace Y] (h : Global X) {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] [∀ i, Algebra.FiniteType K (T i)]
    [∀ i, IsIntegrallyClosed (T i)] (c : ∀ i, Affine L (T i))
    (cover : ∀ y : Y, ∃ i, y ∈ (c i).domain) (test : ∀ i, Embedding X (T i)) :
    CartierRetractions L := by
  classical
  intro I hi
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i => ((c i).domain : Set Y)) (fun i => (c i).domain.isOpen)
    (fun y _ => Set.mem_iUnion.mpr (cover y))
  choose r hn hr using fun i : ↥s => (c i.val).clear_poles hi
  obtain ⟨_, _, hall⟩ := h
  obtain ⟨e, he, D, hd, ho, hchart, _⟩ :=
    hall E (↥s) (fun i => T i.val) (fun i => test i.val)
      (fun i => (r i : E)) (fun i => (r i).property)
      (fun i h0 => hn i (Subtype.ext h0))
  refine ⟨e, he, ⟨stableRetraction hd ho ?_⟩⟩
  intro y z hz
  obtain ⟨i, hi', p, rfl⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  let j : ↥s := ⟨i, hi'⟩
  exact (c i).pole_regular hd (hn j) (hchart j) p (hr j p z hz)

end
end Char2Atlas
