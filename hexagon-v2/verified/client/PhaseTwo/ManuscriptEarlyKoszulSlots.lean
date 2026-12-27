import PhaseTwo.ManuscriptEarlyKoszulParts

/-! # Finite free terms with assigned multidegrees -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]

structure Slots (I : Type) where
  idx : Type
  [fin : Fintype idx]
  deg : idx → D I
  nn (i : idx) : 0 ≤ deg i

attribute [instance] Slots.fin

variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] 

def Slots.Pure [Fintype I] (X : Slots I) (r : ℕ) : Prop := ∀ i, size (X.deg i) = r

def Slots.Bound [Fintype I] (X : Slots I) (r : ℕ) : Prop := ∀ i, size (X.deg i) ≤ r

def origin (I : Type) : Slots I := ⟨Unit,fun _ => 0,fun _ => le_rfl⟩

def rows (M : Parts R B) (X : Slots I) (a : D I) : Submodule K (X.idx → B) :=
  Submodule.pi Set.univ (fun i => M (a-X.deg i))

variable {M : Parts R B} {x : X.idx → B}

theorem rows_iff : x ∈ rows M X a ↔ ∀ i, x i ∈ M (a-X.deg i) :=
  ⟨fun h i => h i trivial,fun h i _ => h i⟩

theorem rows_smul {u : A} (hu : u ∈ R a) (hx : x ∈ rows M X b) :
    u • x ∈ rows M X (a+b) :=
  rows_iff.mpr fun i => M.mul_at hu (rows_iff.mp hx i) (by abel)

theorem rows_pos (hx : x ∈ rows M X a) (hn : x ≠ 0) : 0 ≤ a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact (X.nn i).trans (sub_nonneg.mp (M.pos (rows_iff.mp hx i) hi))

theorem rows_finite (M : Parts R B) (X : Slots I) (a : D I) :
    Module.Finite K (rows M X a) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_pi fun i => Module.Finite.iff_fg.mp (M.finite (a-X.deg i)))

def free (R : RingParts K A I) (X : Slots I) : Parts R (X.idx → A) :=
  ⟨rows R.reg X,fun hu hx => rows_smul hu hx,fun hx hn => rows_pos hx hn,rows_finite _ _⟩

theorem rows_small [Fintype I] {n : ℕ} (hp : X.Pure n)
    (hx : x ∈ rows M X a) (h : size a < n) : x = 0 := by
  funext i
  apply M.of_neg (rows_iff.mp hx i)
  intro he
  exact h.not_ge ((hp i).ge.trans (size_mono (sub_nonneg.mp he)))

theorem rows_origin {x : (origin I).idx → B} : x ∈ rows M (origin I) a ↔ x () ∈ M a := by
  rw [rows_iff]
  change (∀ i : Unit, x i ∈ M (a-0)) ↔ _
  rw [sub_zero]
  exact ⟨fun h => h (),fun h i => by cases i;exact h⟩

theorem rows_single (M : Parts R B) (i : X.idx) {y : B} (hy : y ∈ M (a-X.deg i)) :
    Pi.single i y ∈ rows M X a := by
  apply rows_iff.mpr
  intro j
  by_cases h : j = i
  · subst j;rw [Pi.single_eq_same];exact hy
  · rw [Pi.single_eq_of_ne h];exact Submodule.zero_mem _

end
end PhaseTwo.Manuscript.Koszul
