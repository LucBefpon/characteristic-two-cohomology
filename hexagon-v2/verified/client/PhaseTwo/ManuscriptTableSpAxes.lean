import PhaseTwo.ManuscriptTableSpOmega

/-! # §9, possible images of the two long roots -/
namespace PhaseTwo.ManuscriptTable
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P} {a : F.P}

namespace Sp

private theorem even_table : ∀ z ∈ signed, bothEven z →
    z = (2,0) ∨ z = -((2,0) : ℤ × ℤ) ∨ z = (0,2) ∨ z = -((0,2) : ℤ × ℤ) := by decide

namespace Based
variable (B : Based d)

theorem even_root {x : F.P} (hx : x ∈ d.signedRoots) (he : bothEven (B.coord x)) :
    x = B.θ ∨ x = -B.θ ∨ x = B.β ∨ x = -B.β := by
  have hc := even_table _ ((B.signed_iff x).mp hx) he
  rwa [← B.θ_eq,← B.β_eq,← map_neg,← map_neg,B.coord.injective.eq_iff,
    B.coord.injective.eq_iff,B.coord.injective.eq_iff,B.coord.injective.eq_iff] at hc

theorem double_coordinates (x : F.P) :
    x+x = (B.coord x).1 • B.θ + (B.coord x).2 • B.β := by
  apply B.coord.injective
  rw [map_add,map_add,map_smul,map_smul,B.θ_eq,B.β_eq]
  apply Prod.ext <;> simp <;> omega

theorem hom_ext {u v : F.P →ₗ[ℤ] F.P} (hθ : u B.θ = v B.θ) (hβ : u B.β = v B.β)
    (x : F.P) : u x = v x := by
  have he : u (x+x) = v (x+x) := by rw [B.double_coordinates x,map_add,map_add,
    map_smul,map_smul,map_smul,map_smul,hθ,hβ]
  rw [map_add,map_add] at he
  funext i
  have hi := congrFun he i
  simp only [Pi.add_apply] at hi
  omega

variable [Infinite K]

theorem axis_image (hw : WeylInvolution d w) {x : F.P}
    (hx : x ∈ d.roots) (he : bothEven (B.coord x)) :
    w x = B.θ ∨ w x = -B.θ ∨ w x = B.β ∨ w x = -B.β :=
  B.even_root (hw.signed_mem ((d.mem_signedRoots _).mpr (.inl hx))) ((B.even_preserved w x).mp he)

omit [Infinite K] in
theorem axis_distinct : B.β ≠ B.θ ∧ B.β ≠ -B.θ := by
  constructor <;> intro he <;> have ht := congrArg B.coord he
  · rw [B.β_eq,B.θ_eq] at ht
    exact (by decide : ((0,2) : ℤ × ℤ) ≠ (2,0)) ht
  rw [B.β_eq,map_neg,B.θ_eq] at ht
  exact (by decide : ((0,2) : ℤ × ℤ) ≠ -(2,0)) ht

theorem second_axis (hw : WeylInvolution d w) (hθ : w B.θ = B.θ ∨ w B.θ = -B.θ) :
    w B.β = B.β ∨ w B.β = -B.β := by
  rcases B.axis_image hw B.β_mem (by rw [B.β_eq]; decide) with ht|ht|ht
  · rcases hθ with h|h
    · exact (B.axis_distinct.1 (w.injective (ht.trans h.symm))).elim
    exact (B.axis_distinct.2 (w.injective (by rw [ht,map_neg,h,neg_neg]))).elim
  · rcases hθ with h|h
    · exact (B.axis_distinct.2 (w.injective (by rw [ht,map_neg,h]))).elim
    exact (B.axis_distinct.1 (w.injective (ht.trans h.symm))).elim
  exact ht

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
