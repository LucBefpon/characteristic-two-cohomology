import PhaseTwo.OrbitFieldChainRight
import CharTwo.SymbolSquareRows

/-! # Literal squares and the relative Frobenius image of a subalgebra -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit


def relative (U : Subalgebra K A) : Subalgebra K A := Algebra.adjoin K (squareSet U)

theorem square_mem {U : Subalgebra K A} {a : A} (ha : a ∈ U) : a^2 ∈ relative U :=
  Algebra.subset_adjoin ⟨a,ha,rfl⟩

theorem relative_le {U V : Subalgebra K A} (h : ∀ a ∈ U, a^2 ∈ V) : relative U ≤ V :=
  Algebra.adjoin_le fun _ ⟨a,ha,e⟩ => e ▸ h a ha

theorem relative_mono {U V : Subalgebra K A} (h : U ≤ V) : relative U ≤ relative V :=
  relative_le fun _ ha => square_mem (h ha)

theorem relative_span (U : Subalgebra K A) :
    (relative U).toSubmodule = Submodule.span K (squareSet U) := by
  let M : Submonoid A := {
    carrier := squareSet U
    one_mem' := ⟨1,U.one_mem,one_pow _⟩
    mul_mem' := by
      rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a*b,U.mul_mem ha hb,mul_pow _ _ _⟩ }
  change (Algebra.adjoin K (M : Set A)).toSubmodule = _
  rw [Algebra.adjoin_eq_span,M.closure_eq]
  rfl

theorem relative_map (U : Subalgebra K A) : relative U = (squares K U).map U.val := by
  apply le_antisymm
  · apply relative_le
    intro a ha
    exact ⟨_,sq_mem K (⟨a,ha⟩ : U),rfl⟩
  apply Subalgebra.map_le.mpr
  apply Algebra.adjoin_le
  rintro _ ⟨a,rfl⟩
  exact square_mem a.property

theorem relative_inf (U : Subalgebra K A) : relative U ≤ U ⊓ squares K A :=
  relative_le fun a ha => ⟨U.pow_mem ha _,sq_mem K a⟩

theorem relative_perfect [CharP K 2] (h : ∀ c : K, ∃ b, b^2 = c)
    (U : Subalgebra K A) : (relative U : Set A) = squareSet U := by
  ext a
  constructor
  · intro ha
    rw [relative_map] at ha
    obtain ⟨b,hb,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := squares_root h hb
    exact ⟨v,v.property,rfl⟩
  rintro ⟨b,hb,rfl⟩
  exact square_mem hb

end
end PhaseTwo.OrbitFieldChain
