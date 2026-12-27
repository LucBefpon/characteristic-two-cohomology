import Char2AtlasCanonical

/-! The Zariski closure of a point orbit. Irreducibility follows from the
regular families on charts and connectedness of the group. -/
namespace Char2Atlas
open TopologicalSpace
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (translate idealSet)
open PhaseTwo.ManuscriptEmbedding.ChartModel (translate_one)
open PhaseTwo.ManuscriptEmbedding.Atlas (Embedding Near factor vanish_iff vanish_base)
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    {L : Y → Subalgebra K E} {T : ι → Subalgebra K E}
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

namespace Action
variable (α : Action X L)

def orbit (y : Y) : Set Y := Set.range fun g => α.move g y

def orbitClosure (y : Y) : Set Y := closure (α.orbit y)

theorem orbitClosure_invariant (y : Y) : α.Invariant ⊤ (α.orbitClosure y) := by
  intro g _
  apply Set.MapsTo.closure _ (α.cont g)
  rintro _ ⟨f, rfl⟩
  exact ⟨f * g, α.mul f g y⟩

variable [∀ y, IsLocalRing (L y)] [PreirreducibleSpace Y] [∀ i, IsFractionRing (T i) E]
    [∀ i, Algebra.FiniteType K (T i)] {c : ∀ i, Affine L (T i)}

theorem near_stay (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (test : ∀ i, Embedding X (T i)) {y : Y} {U : Opens Y} (hy : y ∈ U) :
    Near (fun g => α.move g y ∈ U) := by
  obtain ⟨i, p, rfl⟩ := cover y
  obtain ⟨s, hs, hle⟩ := (c i).smaller hy
  have hr := (test i).regular
  have hl := (c i).marked p
  have hn : translate X E 1 s ∉ idealSet (IsLocalRing.maximalIdeal (L ((c i).pt p))) := by
    rw [translate_one, ← vanish_iff hl, vanish_base hl]
    exact hs
  refine ((hr.returns hl).and ((hr.family p.isPrime s).unit hl hn)).mono fun g hg => ?_
  obtain ⟨q, hq⟩ := (α.defined_iff sep cover i p g).mp hg.1.1
  apply hle
  rw [← hq, (c i).mem_basic]
  intro hs'
  apply hg.2
  apply α.pull_zero g ((c i).pt p)
  rw [← hq]
  exact ((c i).marked q).base s |>.imp fun _ hh => hh.mpr hs'

theorem orbit_irreducible [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (test : ∀ i, Embedding X (T i)) (y : Y) : IsIrreducible (α.orbit y) := by
  refine ⟨⟨_, 1, rfl⟩, ?_⟩
  rintro U V hU hV ⟨_, ⟨g, rfl⟩, hu⟩ ⟨_, ⟨h, rfl⟩, hv⟩
  have nu := α.near_stay sep cover test (U := ⟨U, hU⟩) hu
  have nv := α.near_stay sep cover test (U := ⟨V, hV⟩) hv
  obtain ⟨a, ha, hh⟩ := nu.and nv.inv
  have hc : G.Connected ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
    red.connected K
  obtain ⟨f, _, hf, hf'⟩ := factor hc ha (g⁻¹ * h) (Subgroup.mem_top _)
  refine ⟨α.move (g * f) y, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [α.mul]
    exact (hh f hf).1
  · have h' := (hh _ hf').2
    rw [← α.mul, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc, mul_inv_cancel_left] at h'
    exact h'

end Action
end
end Char2Atlas
