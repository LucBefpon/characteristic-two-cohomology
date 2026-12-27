import CharTwo.VertexParameterBound
import CharTwo.VertexSectionBound

/-!
# The higher-column input from a shifted polynomial basis on the puncture

It suffices to construct a graded free parameter decomposition for the
section ring with all shifts in `[0,D]`, where `D` is the number of selected
square coordinates. This implication does not assume local cohomology
vanishing, the equality of cohomology and sections, or injectivity of
evaluation. Producing such a decomposition for the reductive groups is a
separate mathematical task.
-/

noncomputable section
namespace CharTwo.Vertex

open MvPolynomial Cover

set_option autoImplicit false

namespace Cover
variable {R ι : Type} [CommRing R] [DecidableEq ι] [Fintype ι]

/-- Lift a positive-column cochain without imposing a degree condition. -/
theorem pull_positive (r : ι → R) {p : ℕ} {a : Family (images r)}
    (ha : ∀ s : Finset ι, s.card ≠ p+1 → a s = 0) :
    ∃ b : Family r, (∀ s : Finset ι, s.card ≠ p+1 → b s = 0) ∧ push r b = a := by
  have entry (s : Finset ι) :
      ∃ x, (s.card ≠ p+1 → x = 0) ∧ forward r s x = a s := by
    by_cases hs : s.card = p+1
    · obtain ⟨x,hx⟩ := (forward_bijective r (Finset.card_pos.mp (show 0 < s.card by omega))).2 (a s)
      exact ⟨x,fun hn => (hn hs).elim,hx⟩
    exact ⟨0,fun _ => rfl,(map_zero _).trans (ha s hs).symm⟩
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice entry
  exact ⟨b,fun s => (hb s).1,funext fun s => (hb s).2⟩

end Cover

variable {ι K B : Type} [Field K] [CharP K 2] [DecidableEq ι]
    {D : Differential K (Poly ι K)} {p : ℕ} {q : ℤ} {J : Finset ι}

/-- An explicit parametrization of the *section ring*. The chosen
degree-two variables are a subset of the restricted square classes. -/
abbrev SectionParameters (D : Differential K (Poly ι K)) (J : Finset ι) (B : Type) :=
  Stage.Parameters K B (images (squareClass D)) (SectionHom D) J

theorem sectionDegreeRules (D : Differential K (Poly ι K)) :
    Stage.DegreeRules (images (squareClass D)) (SectionHom D) where
  zero := SectionHom.zero D
  one := by
    have he : Hom 0 (1 : Poly ι K) := by
      simpa only [map_one,Nat.cast_zero] using hom_nat.mpr (isHomogeneous_C ι (1 : K))
    have ha := SectionHom.global (D := D) (z := 1) he
    rw [map_one,map_one] at ha
    exact ha
  mul := fun hx hy => hx.mul hy
  coord := by
    intro i
    have he : Hom 2 ((X i : Poly ι K) ^ 2) := by
      simpa using hom_nat.mpr ((isHomogeneous_X K i).pow 2)
    exact SectionHom.global (D := D) (z := ⟨X i ^ 2,by rw [pow_two];exact d_square D _⟩) he

theorem noNegative_of_parameters (A : SectionParameters D J B) : NoNegative D :=
  fun _ hq _ hx => A.negative hq hx

variable [Fintype ι]

/-- Retain a single internal degree everywhere in a Čech cochain. -/
def projectRow (h : Quadratic D) (q : ℤ) (a : Cochain D) : Cochain D :=
  fun s => project h s q (a s)

theorem projectRow_cob (h : Quadratic D) (q : ℤ) (a : Cochain D) :
    projectRow h q (cob D a) = cob D (projectRow h q a) := by
  funext s
  rw [projectRow,cob,coboundary_apply,coboundary_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => project_change h (Finset.erase_subset i s) q _

omit [DecidableEq ι] in
theorem CoGrade.projectRow_eq (h : Quadratic D) {a : Cochain D} (ha : CoGrade D p q a) :
    projectRow h q a = a :=
  funext fun s => ((ha s).1.project_eq h q).trans (ite_eq_left rfl)

omit [DecidableEq ι] in
theorem projectRow_grade (h : Quadratic D) (q : ℤ) {b : Cochain D}
    (hb : ∀ s : Finset ι, s.card ≠ p → b s = 0) : CoGrade D p q (projectRow h q b) := by
  intro s
  rw [projectRow]
  exact ⟨project_hom _ _ _ _,fun hs => by rw [hb _ hs,map_zero]⟩

/-- The eventual Koszul calculation only needs to give an ungraded
primitive. Its homogeneous projection is taken after pulling back. -/
def SectionPrimitives (D : Differential K (Poly ι K)) : Prop :=
  let r := images (squareClass D)
  ∀ {p : ℕ} {q : ℤ} {a : Family r}, 0 < ((p+1 : ℕ) : ℤ) + q →
    Homogeneous r (Stage.ChartDegree r (SectionHom D)) (p+1) q a →
    coboundary r a = 0 →
    ∃ b, (∀ s : Finset ι, s.card ≠ p → b s = 0) ∧ a = coboundary r b

theorem high_of_primitives (h : Quadratic D) (hu : SectionPrimitives D) : HighColumns D := by
  intro p q hq a ha hz
  have ha' : Homogeneous (squareClass D) (LocalHom D) (p+2) q a := ha
  have hs : Homogeneous (images (squareClass D))
      (Stage.ChartDegree (images (squareClass D)) (SectionHom D)) (p+2) q
      (push (squareClass D) a) := (grades_correspond D).send ha'
  have hz' : coboundary (images (squareClass D)) (push (squareClass D) a) = 0 := by
    rw [← push_coboundary,show coboundary (squareClass D) a = 0 from hz,map_zero]
  obtain ⟨f,hf,he⟩ := hu hq hs hz'
  obtain ⟨b,hb,he'⟩ := pull_positive (squareClass D) hf
  rw [← he',← push_coboundary] at he
  have heq : a = cob D b := push_inj ha'.empty (coboundary_empty b) he
  refine ⟨projectRow h q b,projectRow_grade h q hb,?_⟩
  exact (ha.projectRow_eq h).symm.trans
    ((congrArg (projectRow h q) heq).trans (projectRow_cob h q b))

/-- Vanishing in all higher columns of positive total degree. This
discharges the input to the two-column elimination by the parameter
calculation, without requiring a local cohomology comparison theorem. -/
theorem high_of_parameters [Fintype B] (h : Quadratic D) (A : SectionParameters D J B) :
    HighColumns D := by
  apply high_of_primitives h
  intro p q a hq ha hz
  exact A.primitive (sectionDegreeRules D) hq ha hz

/-- The vertex isomorphism from finite free coordinates on the punctured
section ring. Both the high-degree bound and negative endpoint are derived. -/
theorem vertex_by_parameters [Fintype B] [Nonempty B] (h : Quadratic D)
    (A : SectionParameters D J B) : Function.Bijective (restrict D) := by
  let := A.nontrivial
  exact vertex h (high_of_parameters h A) (noNegative_of_parameters A)

theorem graded_by_parameters [Fintype B] [Nonempty B] (h : Quadratic D)
    (A : SectionParameters D J B) (n : ℕ) (x : D.H) :
    SectionHom D n (restrict D x) ↔ x ∈ D.piece (homogeneousSubmodule ι K n) := by
  let := A.nontrivial
  exact restriction_piece h (high_of_parameters h A) (noNegative_of_parameters A) n x

end CharTwo.Vertex
