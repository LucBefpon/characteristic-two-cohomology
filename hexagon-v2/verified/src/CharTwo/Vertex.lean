import CharTwo.VertexCriterion
import CharTwo.VertexFilteredRing
import CharTwo.VertexAssociatedSplit

/-!
# The vertex step and evaluation detection

For a quadratic differential on a polynomial algebra, the reducedness
input on the puncture and the higher Čech vanishing on its section ring
give detection on all of cohomology. Finiteness of sections, or the
separate vanishing of negative sections, gives the full vertex isomorphism.
-/

noncomputable section
namespace CharTwo.Vertex

set_option autoImplicit false

variable {ι K : Type} [Field K] [CharP K 2] [DecidableEq ι]
    {D : Differential K (Poly ι K)}

variable [Fintype ι]

/-- Detection uses the kernel column only. No conclusion on negative
sections or module finiteness is needed here. -/
theorem evaluation_injective (h : Quadratic D) [Nontrivial ↥(Puncture D)]
    [IsReduced ↥(Puncture D)] (hu : SectionHigh D) : Function.Injective D.eval :=
  D.eval_injective_iff.mpr
    (isReduced_of_injective (restrict D) (restriction_injective h (high_iff_sectionHigh.mpr hu)))

theorem cohomology_domain (h : Quadratic D) [IsDomain ↥(Puncture D)]
    (hu : SectionHigh D) : IsDomain D.H :=
  Function.Injective.isDomain (restrict D) (restriction_injective h (high_iff_sectionHigh.mpr hu))

/-- Concrete form of the section 7 implication. The point, reducedness
of the off-origin charts, finiteness of the equalizer, and higher-column
vanishing on the equalizer are the geometric inputs. -/
theorem vertex_and_detection (h : Quadratic D) {x : ι → K} (hx : ZeroOf D x)
    (hn : x ≠ 0) (hr : ∀ i : ι, IsReduced (Local D {i}))
    [Module.Finite D.H ↥(Puncture D)] (hu : SectionHigh D) :
    Function.Bijective (restrict D) ∧ Function.Injective D.eval ∧
      ∀ n : ℕ, ∀ a : D.H, SectionHom D n (restrict D a) ↔
        a ∈ D.piece (MvPolynomial.homogeneousSubmodule ι K n) := by
  let := puncture_nontrivial hx hn
  let := puncture_reduced hr
  exact ⟨vertex_of_sectionHigh h hu, evaluation_injective h hu,
    restriction_piece h (high_iff_sectionHigh.mpr hu) (noNegative_of_finite h)⟩

/-- A shifted free parameter basis on the puncture implies the isomorphism
and, for reduced charts, injectivity into the reduced cone. -/
theorem detection_by_parameters {B : Type} [Fintype B] [Nonempty B] {J : Finset ι}
    (h : Quadratic D) (A : SectionParameters D J B)
    (hr : ∀ i : ι, IsReduced (Local D {i})) :
    Function.Bijective (restrict D) ∧ Function.Injective D.eval := by
  let := A.nontrivial
  let := puncture_reduced hr
  exact ⟨vertex_by_parameters h A,
    evaluation_injective h (high_iff_sectionHigh.mp (high_of_parameters h A))⟩

/-- The regular-sequence route with the off-origin input stated in terms
of the actual local rings at rational points of the cone. -/
theorem detection_by_regular [IsAlgClosed K] [Module.Finite D.H ↥(Puncture D)]
    {J : Finset ι} (h : Quadratic D) {x : ι → K} (hx : ZeroOf D x) (hn : x ≠ 0)
    (hl : ∀ (y : ι → K) (hy : ZeroOf D y), y ≠ 0 → IsReduced (PointLocal hy))
    (hr : Regular.Chain (sectionCoordinates D J) ∅)
    (ht : Regular.TopBound (sectionCoordinates D J) (SectionHom D)) :
    Function.Bijective (restrict D) ∧ Function.Injective D.eval ∧
      ∀ n : ℕ, ∀ a : D.H, SectionHom D n (restrict D a) ↔
        a ∈ D.piece (MvPolynomial.homogeneousSubmodule ι K n) := by
  let := puncture_reduced (reduced_charts_of_points hl)
  exact vertex_and_detection h hx hn (reduced_charts_of_points hl)
    (high_iff_sectionHigh.mp (high_of_regular h (noNegative_of_finite h) hr ht))

/-- The vertex proposition with only the off-origin and higher-column
inputs, for a domain cone containing two different directions. -/
theorem detection_by_cone [IsAlgClosed K] [IsDomain D.Cone] (h : Quadratic D)
    (hd : TwoDirections D)
    (hl : ∀ (y : ι → K) (hy : ZeroOf D y), y ≠ 0 → IsReduced (PointLocal hy))
    (hu : SectionHigh D) :
    Function.Bijective (restrict D) ∧ Function.Injective D.eval ∧
      ∀ n : ℕ, ∀ a : D.H, SectionHom D n (restrict D a) ↔
        a ∈ D.piece (MvPolynomial.homogeneousSubmodule ι K n) := by
  obtain ⟨hf,_⟩ := sections_of_local h hd hl
  obtain ⟨x,hx,hn⟩ := hd.nonzero
  exact vertex_and_detection h hx hn (reduced_charts_of_points hl) hu

/-- A version with a regular sequence and the top degree bound on the
parameter quotient in place of the higher-column assumption. -/
theorem detection_by_cone_regular [IsAlgClosed K] [IsDomain D.Cone]
    {J : Finset ι} (h : Quadratic D) (hd : TwoDirections D)
    (hl : ∀ (y : ι → K) (hy : ZeroOf D y), y ≠ 0 → IsReduced (PointLocal hy))
    (hr : Regular.Chain (sectionCoordinates D J) ∅)
    (ht : Regular.TopBound (sectionCoordinates D J) (SectionHom D)) :
    Function.Bijective (restrict D) ∧ Function.Injective D.eval ∧
      ∀ n : ℕ, ∀ a : D.H, SectionHom D n (restrict D a) ↔
        a ∈ D.piece (MvPolynomial.homogeneousSubmodule ι K n) := by
  obtain ⟨hf,_⟩ := sections_of_local h hd hl
  obtain ⟨x,hx,hn⟩ := hd.nonzero
  exact detection_by_regular h hx hn hl hr ht

/-- The punctured-cone proposition using an arbitrary regular sequence of
quadratic sections whose residue vanishes above the parameter count. -/
theorem detection_by_arbitrary_regular [IsAlgClosed K] [IsDomain D.Cone]
    {σ : Type} [Fintype σ] [DecidableEq σ] {r : σ → ↥(Puncture D)}
    (h : Quadratic D) (hd : TwoDirections D)
    (hl : ∀ (y : ι → K) (hy : ZeroOf D y), y ≠ 0 → IsReduced (PointLocal hy))
    (hq : ∀ i, SectionHom D 2 (r i)) (hr : Regular.Chain r ∅)
    (ht : Regular.TopBound r (SectionHom D)) :
    Function.Bijective (restrict D) ∧ Function.Injective D.eval ∧
      ∀ n : ℕ, ∀ a : D.H, SectionHom D n (restrict D a) ↔
        a ∈ D.piece (MvPolynomial.homogeneousSubmodule ι K n) := by
  obtain ⟨hf,hdom⟩ := sections_of_local h hd hl
  exact detection_by_cone h hd hl
    (high_iff_sectionHigh.mp (high_of_any_regular h (noNegative_of_finite h) hq hr ht))

/-- The system of quadratic parameters is constructed in this proof.
The regularity and socle assertion still needs the geometric input. -/
theorem detection_by_regular_socle [IsAlgClosed K] [IsDomain D.Cone]
    (h : Quadratic D) (hd : TwoDirections D)
    (hl : ∀ (y : ι → K) (hy : ZeroOf D y), y ≠ 0 → IsReduced (PointLocal hy))
    (hs : RegularSocle D) :
    Function.Bijective (restrict D) ∧ Function.Injective D.eval ∧
      ∀ n : ℕ, ∀ a : D.H, SectionHom D n (restrict D a) ↔
        a ∈ D.piece (MvPolynomial.homogeneousSubmodule ι K n) :=
  detection_by_cone h hd hl (high_iff_sectionHigh.mp (high_of_regular_socle h hd hl hs))

/-- The height-filtration version. A homogeneous associated graded ring
with the regularity and socle bounds suffices. Both the polynomial
normalization and its deformation to the actual section ring are proved
inside the argument. -/
theorem detection_by_filtered_socle [IsAlgClosed K] [IsDomain D.Cone]
    {C : Type} [CommRing C] [Algebra K C] [Nontrivial C] [Algebra.FiniteType K C]
    {HC : ℤ → C → Prop} (G : Regular.Grading (algebraMap K C) HC)
    (A : Transfer.Split K HC (SectionHom D))
    (h : Quadratic D) (hd : TwoDirections D)
    (hl : ∀ (y : ι → K) (hy : ZeroOf D y), y ≠ 0 → IsReduced (PointLocal hy))
    (hc : Free.Connected K HC) (hs : Free.RegularSocle K HC) :
    Function.Bijective (restrict D) ∧ Function.Injective D.eval ∧
      ∀ n : ℕ, ∀ a : D.H, SectionHom D n (restrict D a) ↔
        a ∈ D.piece (MvPolynomial.homogeneousSubmodule ι K n) := by
  obtain ⟨hf,hdom⟩ := sections_of_local h hd hl
  exact detection_by_cone h hd hl (high_iff_sectionHigh.mp
    (high_of_filtered_socle G A h (noNegative_of_finite h) hc hs))

/-- A comparison of the actual Rees quotient with a graded domain
suffices. The comparison determines all required linear splittings,
and the parameter pairing and regularity are used on C alone. -/
theorem ring_of_associated_pairing [IsAlgClosed K] [IsDomain D.Cone]
    {C : Type} [CommRing C] [Algebra K C] [IsDomain C] [Algebra.FiniteType K C]
    {HC : ℤ → C → Prop} {J : Increasing K ↥(Puncture D)}
    (G : Regular.Grading (algebraMap K C) HC)
    (A : Transfer.Associated K J HC (SectionHom D))
    (h : Quadratic D) (hd : TwoDirections D)
    (hl : ∀ (y : ι → K) (hy : ZeroOf D y), y ≠ 0 → IsReduced (PointLocal hy))
    (hc : Free.Connected K HC) (hs : Free.RegularPairing K HC) :
    HighColumns D ∧ Function.Bijective (restrict D) ∧ IsDomain D.H ∧
      Function.Injective D.eval ∧ Gorenstein D.H ∧
      ∀ n : ℕ, ∀ a : D.H, SectionHom D n (restrict D a) ↔
        a ∈ D.piece (MvPolynomial.homogeneousSubmodule ι K n) := by
  obtain ⟨hf,hdom⟩ := sections_of_local h hd hl
  have hn := noNegative_of_finite h
  obtain ⟨hu,he,hd',hi,hg⟩ :=
    ring_of_filtered_pairing G (A.split G (sectionGrading h hn)) h hd hl hc hs
  exact ⟨hu,he,hd',hi,hg,restriction_piece h hu hn⟩

end CharTwo.Vertex
