import PhaseTwo.ManuscriptLateSmallAction

/-! # Corollary 12.4, the three quadratic space embeddings -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

def embed₃ (R : Type) [CommRing R] : Space 1 false R →ₗ[R] M 1 R where
  toFun := three
  map_add' := by
    intro x y
    ext i j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> rfl
  map_smul' := by
    intro c x
    ext i j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> rfl

def E₃ (R : Type) [CommRing R] [CharP R 2] : Realization 1 false 1 R where
  e := embed₃ R
  inj := (injective_iff_map_eq_zero _).mpr three_zero
  radical := by
    intro i
    change Fin 1 at i
    fin_cases i
    change three (Pi.single (.inr ⟨0,by decide⟩) 1) = _
    rw [J₂]
    simp [three]
  norm := fun x => by
    change (three x).det ^ 2 = SO.form x ^ (2 * 1)
    rw [determinant₃,pow_mul,pow_one]

theorem embed₃_map (x : Space 1 false R) (φ : R →+* S) :
    (three x).map φ = three (φ ∘ x) := by
  ext i j
  change Fin 2 at i j
  fin_cases i <;> fin_cases j <;> rfl


def embed₄ (R : Type) [CommRing R] : Space 2 true R →ₗ[R] M 1 R where
  toFun := four
  map_add' := by
    intro x y
    ext i j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> rfl
  map_smul' := by
    intro c x
    ext i j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> rfl

def E₄ (R : Type) [CommRing R] [CharP R 2] : Realization 2 true 1 R where
  e := embed₄ R
  inj := (injective_iff_map_eq_zero _).mpr four_zero
  radical := by
    intro i
    exact Fin.elim0 i
  norm := fun x => by
    change (four x).det ^ 2 = SO.form x ^ (2 * 1)
    rw [determinant₄,pow_mul,pow_one]

theorem embed₄_map (x : Space 2 true R) (φ : R →+* S) :
    (four x).map φ = four (φ ∘ x) := by
  ext i j
  change Fin 2 at i j
  fin_cases i <;> fin_cases j <;> rfl


def embed₅ (R : Type) [CommRing R] : Space 2 false R →ₗ[R] M 2 R where
  toFun := five
  map_add' := by
    intro x y
    ext i j
    change Fin 4 at i j
    fin_cases i <;> fin_cases j <;> simp [five,primitive]
  map_smul' := by
    intro c x
    ext i j
    change Fin 4 at i j
    fin_cases i <;> fin_cases j <;> simp [five,primitive]

def E₅ (R : Type) [CommRing R] [CharP R 2] : Realization 2 false 2 R where
  e := embed₅ R
  inj := (injective_iff_map_eq_zero _).mpr five_zero
  radical := by
    intro i
    change Fin 1 at i
    fin_cases i
    change five (Pi.single (.inr ⟨0,by decide⟩) 1) = _
    rw [J₄]
    simp [five,primitive]
  norm := fun x => by
    change (five x).det ^ 2 = SO.form x ^ (2 * 2)
    rw [determinant₅,pow_mul]

theorem embed₅_map (x : Space 2 false R) (φ : R →+* S) :
    (five x).map φ = five (φ ∘ x) := by
  ext i j
  change Fin 4 at i j
  fin_cases i <;> fin_cases j <;> simp [five,primitive]

end
end PhaseTwo.ManuscriptLate.Small
