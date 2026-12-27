import CharTwo.SymbolVelocity
import CharTwo.VertexChartGrade

/-!
# The lower morphism for a smooth affine group

The target here is the very same Čech equalizer of polynomial cohomology
that occurs in the vertex theorem. Its sections are graded by the actual
localized homogeneous cycle representatives. There is no assumption about
the degree-zero or negative-degree sections.
-/

namespace CharTwo.AffineGroup.Arc
open Symbol MvPolynomial Vertex Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [IsReduced B]
  {G : AffineGroup K A} (c : G.Arc B) (smooth : G.Smooth)
  {r : ℕ} (det : c.Detect r)

omit [Algebra.FiniteType K A] [IsReduced B] in
theorem filtered (n : ℕ) : G.F n ≤ c.order n := by
  let := G.coordinate_char
  exact c.F_le_V n

omit [Algebra.FiniteType K A] [IsReduced B] in
theorem separated (inj : Function.Injective c.evaluate) {x : G.T}
    (hx : ∀ n, x ∈ c.order n) : x = 0 :=
  along_separated (e := c.evaluate.toRingHom) inj hx

omit [Algebra.FiniteType K A] [IsReduced B] in
theorem F_separated (inj : Function.Injective c.evaluate) {x : G.T}
    (hx : ∀ n, x ∈ G.F n) : x = 0 :=
  c.separated inj (fun n => c.filtered n (hx n))

/-- The curve filtration agrees with the representative filtration as soon
as the derivative detects all homogeneous classes. -/
theorem order_eq (smooth : G.Smooth) (all : c.Detect 0) : G.F = c.order := by
  let := G.coordinate_char
  exact c.F_eq_V G.inversionTangent (c.detects_adic smooth all)

theorem square_degree (i : G.Index) : squareClass G.polyD i ∈ polyPiece G.polyD 2 := by
  exact G.polyD.mem_piece.mpr ⟨_, (mem_homogeneousSubmodule _ _).mpr
    ((isHomogeneous_X K i).pow 2), rfl⟩

def sectionCharts (det : c.Detect r) : Charts K G.polyD.H B G.Index where
  g := polyGrading G.model.quadratic
  d := squareClass G.polyD
  deg := square_degree
  ev := c.polyEv
  threshold := r
  detect := det

/-- The clearing relation on polynomial cohomology using the coordinate
squares. The order threshold is a bound for the common denominator. -/
theorem clear (smooth : G.Smooth) (det : c.Detect r) {q : ℕ} {x : G.T}
    (hx : x ∈ c.order q) (i : G.Index) :
    ∃ u ∈ polyPiece G.polyD (q+2*r),
      c.polyEv u = (c.evaluate x).coeff q * (c.polyEv (squareClass G.polyD i)) ^ r := by
  let := G.coordinate_char
  obtain ⟨v, hv, he⟩ := c.clear_linear G.inversionTangent (c.detects_adic smooth det)
    (by omega : r ≤ 2*r) hx (G.coordLift_mem i)
  refine ⟨G.adicCohomologyIso smooth v, (G.adicCohomology_grade smooth _ v).mpr hv, ?_⟩
  rw [c.polyEv_adic smooth v, c.polyEv_square, ← pow_mul]
  exact he

def sectionClearing (smooth : G.Smooth) (det : c.Detect r) :
    Clearing (c.sectionCharts det) c.evaluate.toRingHom where
  exponent := r
  high := by change r ≤ 2 * r; omega
  clear _ _ hx i := c.clear smooth det hx i
  scalar k := by
    change (c.evaluate (algebraMap K G.T k)).coeff 0 = _
    rw [AlgHom.commutes]
    exact Polynomial.coeff_C_zero

/-- The lower homomorphism of the puncture argument. -/
def lower (smooth : G.Smooth) (det : c.Detect r) : Gr c.order →ₐ[K] ↥(Puncture G.polyD) :=
  (c.sectionClearing smooth det).lower

theorem lower_rep {q : ℕ} {x : G.T} (hx : x ∈ c.order q) (i : G.Index) :
    ∃ u ∈ polyPiece G.polyD (q+2*r),
      (c.lower smooth det (term c.order q x hx)).val i *
        localize G.polyD {i} (squareClass G.polyD i) ^ r = localize G.polyD {i} u ∧
      c.polyEv u = (c.evaluate x).coeff q * (c.polyEv (squareClass G.polyD i)) ^ r :=
  (c.sectionClearing smooth det).lower_term_rep hx i

theorem lower_homogeneous {q : ℕ} {x : G.T} (hx : x ∈ c.order q) :
    SectionHom G.polyD q (c.lower smooth det (term c.order q x hx)) := by
  intro i
  obtain ⟨u, hu, he, _⟩ := c.lower_rep smooth det hx i
  obtain ⟨z, hz, rfl⟩ := G.polyD.mem_piece.mp hu
  refine ⟨r, z, ?_, ?_⟩
  · rw [Finset.card_singleton, Nat.cast_one, mul_one,
      show (q : ℤ) + 2 * r = ((q+2*r : ℕ) : ℤ) by omega]
    exact hom_nat.mpr ((mem_homogeneousSubmodule _ _).mp hz)
  · exact (congrArg (fun b : G.polyD.H =>
      (c.lower smooth det (term c.order q x hx)).val i * localize G.polyD {i} b ^ r)
      (Finset.prod_singleton (f := squareClass G.polyD) i)).trans he

theorem lower_graded {q : ℕ} {x : Gr c.order} (hx : x ∈ grade K c.order q) :
    SectionHom G.polyD q (c.lower smooth det x) := by
  obtain ⟨a, ha, rfl⟩ := (mem_grade K _).mp hx
  exact c.lower_homogeneous smooth det ha

/-- The symbol of an actual fixed representative is a global class. -/
theorem lower_symbol {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    c.lower smooth det (term c.order q (cls _ a) (c.filtered q (cls_mem_F ha))) =
      Vertex.restrict G.polyD (G.polyD.cls (G.initialCycle smooth a ha)) := by
  have hmem : G.polyD.cls (G.initialCycle smooth a ha) ∈ polyPiece G.polyD q :=
    G.polyD.mem_piece.mpr ⟨_, (mem_homogeneousSubmodule _ _).mpr
      (G.initial_homogeneous smooth ha), rfl⟩
  let L := c.sectionClearing smooth det
  exact (L.lower_term (c.filtered q (cls_mem_F ha))).trans
    (L.value_eq_res _ hmem (c.polyEv_initial smooth a ha))

theorem lower_injective [IsDomain B] {i : G.Index}
    (hi : (c.family (G.coordLift i)).coeff 1 ≠ 0) :
    Function.Injective (c.lower smooth det) := by
  apply Clearing.lower_injective (i := i)
  change c.polyEv (squareClass G.polyD i) ≠ 0
  rw [c.polyEv_square]
  exact pow_ne_zero _ hi

/-- A trivial vertex kernel promotes the high-degree hypothesis to every
degree. This is sufficient to identify the two filtrations. -/
theorem detect_of_restriction (det : c.Detect r)
    (inj : Function.Injective (Vertex.restrict G.polyD)) : c.Detect 0 := by
  intro _ _ _ ha he
  exact (c.sectionCharts det).detect_all inj ha he

end
end CharTwo.AffineGroup.Arc
