import PhaseTwo.ManuscriptEarlyKoszulArrow

/-! # Cycles of a homogeneous matrix in each multidegree -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

def cycles (f : Arrow R X Y) (M : Parts R B) (a : D I) : Submodule K (X.idx → B) :=
  rows M X a ⊓ LinearMap.ker ((f.act B).restrictScalars K)

variable {M : Parts R B} {x : X.idx → B}

theorem cycles_iff : x ∈ cycles f M a ↔ x ∈ rows M X a ∧ f.act B x = 0 := Iff.rfl

theorem cycles_smul {u : A} (hu : u ∈ R b) (hx : x ∈ cycles f M a) :
    u • x ∈ cycles f M (b+a) := by
  obtain ⟨h,h₀⟩ := cycles_iff.mp hx
  exact cycles_iff.mpr ⟨rows_smul hu h,by rw [map_smul,h₀,smul_zero]⟩

theorem cycles_tensor {v : B} (hv : v ∈ M b) {y : X.idx → A} (hy : y ∈ cycles f R.reg a) :
    (fun i => y i • v) ∈ cycles f M (a+b) := by
  obtain ⟨h,h₀⟩ := cycles_iff.mp hy
  refine cycles_iff.mpr ⟨rows_iff.mpr fun i => M.mul_at (rows_iff.mp h i) hv (by abel),?_⟩
  rw [f.tensor,h₀]
  funext j
  exact zero_smul A v

theorem cycles_finite (f : Arrow R X Y) (M : Parts R B) (a : D I) :
    Module.Finite K (cycles f M a) := by
  let := rows_finite M X a
  exact Module.Finite.of_injective (Submodule.inclusion (show cycles f M a ≤ rows M X a from inf_le_left))
    (Submodule.inclusion_injective _)

def relation (f : Arrow R X Y) : Parts R (X.idx → A) where
  part := cycles f R.reg
  mul := fun hu hx => cycles_smul hu hx
  pos := fun hx hn => rows_pos (cycles_iff.mp hx).1 hn
  finite := cycles_finite f _

theorem cycles_origin {x : (origin I).idx → B} :
    x ∈ cycles (Arrow.zero R (origin I) (origin I)) M a ↔ x () ∈ M a := by
  rw [cycles_iff,rows_origin,Arrow.zero_apply,eq_self_iff_true,and_true]

end
end PhaseTwo.Manuscript.Koszul
