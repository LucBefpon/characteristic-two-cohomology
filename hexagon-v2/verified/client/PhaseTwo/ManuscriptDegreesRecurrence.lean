import PhaseTwo.ManuscriptDegreesProjection
import CharTwo.ExampleG2SL4Group

/-! # Exact character recurrence for cutting by a homogeneous eigenvector -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

def sub (I : Ideal B) (q : ℤ) (a : F.P) : Submodule K B :=
  part red d q a ⊓ I.restrictScalars K

def dimension (I : Ideal B) (q : ℤ) (a : F.P) : ℤ :=
  (finrank K (part red d q a) : ℤ) - finrank K (sub red d I q a)

theorem dimension_bottom (q : ℕ) (a : F.P) :
    dimension red d ⊥ q a = (d.cupChar red q).coeff a := by
  have hz : sub red d ⊥ q a = ⊥ :=
    eq_bot_iff.mpr fun _ h => (Submodule.mem_bot _).mpr (Ideal.mem_bot.mp h.2)
  rw [dimension,hz,finrank_bot,Nat.cast_zero,sub_zero,nat_part,cupChar_coeff]

theorem dimension_zero {I : Ideal B} {q : ℤ} {a : F.P}
    (h : ∀ x ∈ part red d q a, x ∈ I) : dimension red d I q a = 0 := by
  have he : sub red d I q a = part red d q a :=
    inf_eq_left.mpr fun x hx => h x hx
  rw [dimension,he,sub_self]

theorem recurrence {I : Ideal B} (hI : Stable red d I) {i : ℤ} {b : F.P}
    {x : B} (hx : x ∈ part red d i b) (hne : x ≠ 0) (q : ℤ) (a : F.P) :
    dimension red d I q a =
      dimension red d (over I x) q a + dimension red d (under I x) (q-i) (a-b) := by
  let U := sub red d I q a
  let V := part red d (q-i) (a-b)
  let m : B →ₗ[K] B := LinearMap.mul K B x
  have hm : Function.Injective m := by
    let : IsDomain B := G2SL4.reductive_H_isDomain G red F d
    exact fun _ _ he => mul_left_cancel₀ hne he
  have hp {y : B} (hy : y ∈ V) : m y ∈ part red d q a := by
    have h₁ := G.untwistGrading.multiply hx.1 hy.1
    have h₂ := d.weight_mul (G.cupUntwist red.smooth) hx.2 hy.2
    rw [add_sub_cancel] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have hs : U ⊔ V.map m = sub red d (over I x) q a := by
    apply le_antisymm
    · apply sup_le
      · exact fun _ hy => ⟨hy.1,Submodule.mem_sup_left hy.2⟩
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨hp hy,Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨y,rfl⟩)⟩
    intro y hy
    obtain ⟨u,hu,z,hz,he⟩ := Submodule.mem_sup.mp (show y ∈ over I x from hy.2)
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hz
    have h := congrArg (project red d q a) he
    rw [map_add,times red d hx,fixed red d hy.1] at h
    exact Submodule.mem_sup.mpr ⟨_,⟨projected red d q a u,hI u hu q a⟩,_,
      Submodule.mem_map.mpr ⟨_,projected red d (q-i) (a-b) z,rfl⟩,h⟩
  have hi : U ⊓ V.map m = (sub red d (under I x) (q-i) (a-b)).map m := by
    apply le_antisymm
    · rintro _ ⟨hu,y,hy,rfl⟩
      exact ⟨y,⟨hy,mem_under.mpr hu.2⟩,rfl⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨⟨hp hy.1,mem_under.mp hy.2⟩,⟨y,hy.1,rfl⟩⟩
  let := finite_part red d q a
  let : Module.Finite K U := Submodule.finiteDimensional_of_le
    (show U ≤ part red d q a from inf_le_left)
  let : Module.Finite K V := finite_part red d (q-i) (a-b)
  have hr := U.finrank_sup_add_finrank_inf_eq (V.map m)
  rw [hs,hi,← (Submodule.equivMapOfInjective m hm _).finrank_eq,
    ← (Submodule.equivMapOfInjective m hm V).finrank_eq] at hr
  dsimp only [U,V] at hr
  unfold dimension
  omega


end Rational

end
end PhaseTwo.ManuscriptDegrees
