import EveSpinVectorSigned

/-! Exchanging B and B⁻ without changing the signed-axis witnesses.
The two chambers realize opposite polar blades. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
open _root_.PhaseTwo.DerivedCover
open CharTwo.AffineGroup.Flag
open Direct (exponents)
variable [IsAlgClosed K] [Algebra.FiniteType K A] {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}

def oppositeFlag (J : G.Flag) : G.Flag :=
  ⟨J.rank,J.T,J.maximal,J.minus,J.plus,J.negative,J.positive,
    (inf_comm _ _).trans J.opposite⟩

theorem Pos.negate {a : CharTwo.Lattice m} (h : Pos alt u a) :
    Pos alt (fun i => -u i) (-a) := by
  rcases h with ⟨h,i,rfl⟩|⟨i,j,h,b,rfl⟩
  · exact .inl ⟨h,i,rfl⟩
  exact .inr ⟨i,j,h,b,by rw [pm_neg,neg_add]⟩

theorem Axes.negate (h : Axes u) : Axes (fun i => -u i) := by
  intro i
  obtain ⟨y,hy⟩ := h i
  refine ⟨-y,fun j => ?_⟩
  rw [neg_pair,flip_pair,neg_pair,neg_neg,flip_pair,hy]

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Slots.negate (h : Slots π T false u) : Slots π T true (fun i => -u i) := by
  intro t i b
  rw [h]
  cases b <;> simp

theorem opposite_roots (red : G.Reductive) (d : J.Data) (d' : (oppositeFlag J).Data)
    (a : J.P) : a ∈ d'.roots ↔ -a ∈ d.roots :=
  (d'.positive a).trans (d.negative_roots red a).symm

theorem pos_reverse (u : Fin n → CharTwo.Lattice m) (a : CharTwo.Lattice m) :
    Pos alt u (-a) ↔ Pos alt (fun i => -u i) a := by
  constructor <;> intro h <;> simpa only [neg_neg] using h.negate

theorem opposite_based (red : G.Reductive) {u : Fin n → J.P} (hb : Based alt d u)
    (d' : (oppositeFlag J).Data) : Based alt d' (fun i => -u i) := by
  intro a
  exact ((opposite_roots red d d' a).trans (hb (-a))).trans (pos_reverse u a)

variable {a : Axis π} {E : Identification a}
  {c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n} {k : Fin n} {y : J.Y}

theorem SignedAt.reverse (q : SignedAt E r J d g w c k y) (red : G.Reductive)
    (d' : (oppositeFlag J).Data) : SignedAt E r (oppositeFlag J) d' g w c k y := by
  obtain ⟨hR,hk,hy,hg,hi,hw,_,_,ht⟩ := q
  exact ⟨hR,hk,hy,hg,hi,hw,weyl_of_normalizer red d' hw hi,
    normalizer_reflections red d' hw,ht⟩

theorem SignedAt.reverse_realized (q : SignedAt E r J d g w c k y)
    (red : G.Reductive) (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r ≤ n)
    (he : alt = true → Even r) (hb : Based alt d (weights c k))
    (d' : (oppositeFlag J).Data) :
    SignedAt E r (oppositeFlag J) d' g w c k y ∧
      Realized π red d' g w (fun i => -weights c k i) r true := by
  obtain ⟨h,h₂,_⟩ := q.coordinates
  refine ⟨q.reverse red d',?_⟩
  obtain ⟨_,_,_,hg,hi,hw,_⟩ := q
  exact Slots.realized (d := d') h.negate red hπ a hl hr he h₂.negate (opposite_based red hb d') hg hw hi

#print axioms opposite_roots
#print axioms opposite_based
#print axioms SignedAt.reverse
#print axioms SignedAt.reverse_realized
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
