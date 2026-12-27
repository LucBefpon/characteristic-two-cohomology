import PhaseTwo.ManuscriptLateLeadingGram
import PhaseTwo.ManuscriptLateRecognize

/-! # Proposition 12.1, initial monomials of paired products

The free frame entries and the diagonal multipliers are independent
indeterminates. Every admissible product in the rank bound has initial
coefficient one at its specified monomial.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}
variable {I H J U V L : Col n}
variable {w v : Word n} {t j : ℕ}
abbrev Coordinates (n : ℕ) (K : Type) [Field K] := MvPolynomial (Var n) K
abbrev Family (n : ℕ) (K : Type) [Field K] := Polynomial (Coordinates n K)

def height (w : Word n) : ℕ := (w.map fun x => tileDegree x.1 x.2).sum

variable (K)
open MvPolynomial

def letters (a : Letter n) (j : ℕ) : Coordinates n K := monomial (entryMark a j) 1

def diagonal (n j : ℕ) : Coordinates n K := monomial (diagonalMark n j) 1

def witness (n r : ℕ) : Matrix (Letter n) (Letter n) (Family n K) :=
  frameGram (letters K) (diagonal K n) r

theorem pivot (i : Fin n) : letters K (e i) i.val = 1 := by
  simp [letters,entryMark,e]

theorem label_lead (I H : Col n) :
    tileLead (letters K) (diagonal K n) I H = monomial (label I H) 1 := by
  unfold tileLead columnLead letters diagonal label mark shape
  rw [← monomial_sum_one,← monomial_sum_one,← monomial_sum_one,
    monomial_mul_monomial,monomial_mul_monomial,one_mul,one_mul]

variable [CharP K 2]

theorem witness_equations (n r : ℕ) :
    (witness K n r).transpose = witness K n r ∧
      witness K n r * sympJ (Family n K) n * witness K n r = 0 ∧ Cut r (witness K n r) :=
  frame_equations _ _ _ (pivot K)

theorem initial_product (hw : Legal w)
    (hg : ∀ I ∈ columns w, Admissible I ∧ I.card ≤ r) :
    Initial (value (witness K n r) w) (height w) (monomial (signature w) 1) := by
  induction w with
  | nil =>
    simp only [height,signature,value,List.map_nil,List.sum_nil,List.prod_nil]
    simpa using (Initial.one (R := Coordinates n K))
  | cons x w ih =>
    obtain ⟨hx,hw'⟩ := (legal_cons _).mp hw
    change ∀ I ∈ x.1::x.2::columns w, _ at hg
    obtain ⟨hi,hr⟩ := hg x.1 List.mem_cons_self
    obtain ⟨hh,_⟩ := hg x.2 (List.mem_cons_of_mem _ List.mem_cons_self)
    have h := gram_initial (letters K) (diagonal K n) hi hh hx.2 hr
    rw [label_lead] at h
    have h' := ih hw' fun I hI => hg I (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hI))
    have ht := h.mul h'
    rw [monomial_mul_monomial,one_mul] at ht
    exact ht

theorem tableau_initial (x : Tableau n r) :
    Initial (productAt (witness K n r) x) (height x.val) (monomial (signature x.val) 1) :=
  initial_product _ x.property.legal x.property.good

end
end PhaseTwo.ManuscriptLate.Minors
