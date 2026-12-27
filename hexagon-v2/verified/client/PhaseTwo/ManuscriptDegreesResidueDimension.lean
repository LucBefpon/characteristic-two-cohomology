import PhaseTwo.ManuscriptDegreesResidue

/-! # Dimensions after homogeneous cuts with congruent torus weights -/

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

namespace Residue
variable {M : Type} [AddCommGroup M] (u : F.P →+ M)

def sub (I : Ideal B) (q : ℤ) (a : M) : Submodule K B :=
  part red d u q a ⊓ I.restrictScalars K

def dimension (I : Ideal B) (q : ℤ) (a : M) : ℤ :=
  (finrank K (part red d u q a) : ℤ) - finrank K (sub red d u I q a)

theorem dimension_zero {I : Ideal B} {q : ℤ} {a : M}
    (h : ∀ x ∈ part red d u q a, x ∈ I) : dimension red d u I q a = 0 := by
  have he : sub red d u I q a = part red d u q a :=
    inf_eq_left.mpr fun x hx => h x hx
  rw [dimension,he,sub_self]

theorem recurrence {I : Ideal B} (hI : Stable red d u I) {i : ℤ} {b : M}
    {x : B} (hx : x ∈ part red d u i b) (hne : x ≠ 0) (q : ℤ) (a : M) :
    dimension red d u I q a =
      dimension red d u (over I x) q a + dimension red d u (under I x) (q-i) (a-b) := by
  let U := sub red d u I q a
  let V := part red d u (q-i) (a-b)
  let m : B →ₗ[K] B := LinearMap.mul K B x
  have hm : Function.Injective m := by
    let : IsDomain B := (d.cup_normalization red).2
    exact fun _ _ he => mul_left_cancel₀ hne he
  have hp {y : B} (hy : y ∈ V) : m y ∈ part red d u q a := by
    have h₁ := G.untwistGrading.multiply hx.1 hy.1
    have h₂ := band_mul red d u hx.2 hy.2
    rw [add_sub_cancel] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have hs : U ⊔ V.map m = sub red d u (over I x) q a := by
    apply le_antisymm
    · apply sup_le
      · exact fun _ hy => ⟨hy.1,Submodule.mem_sup_left hy.2⟩
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨hp hy,Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨y,rfl⟩)⟩
    intro y hy
    obtain ⟨w,hu,z,hz,he⟩ := Submodule.mem_sup.mp (show y ∈ over I x from hy.2)
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hz
    have h := congrArg (project red d u q a) he
    rw [map_add,times red d u hx,fixed red d u hy.1] at h
    exact Submodule.mem_sup.mpr ⟨_,⟨projected red d u q a w,hI w hu q a⟩,_,
      Submodule.mem_map.mpr ⟨_,projected red d u (q-i) (a-b) z,rfl⟩,h⟩
  have hi : U ⊓ V.map m = (sub red d u (under I x) (q-i) (a-b)).map m := by
    apply le_antisymm
    · rintro _ ⟨hu,y,hy,rfl⟩
      exact ⟨y,⟨hy,mem_under.mpr hu.2⟩,rfl⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨⟨hp hy.1,mem_under.mp hy.2⟩,⟨y,hy.1,rfl⟩⟩
  let := finite_part red d u q a
  let : Module.Finite K U := Submodule.finiteDimensional_of_le
    (show U ≤ part red d u q a from inf_le_left)
  let : Module.Finite K V := finite_part red d u (q-i) (a-b)
  have hr := U.finrank_sup_add_finrank_inf_eq (V.map m)
  rw [hs,hi,← (Submodule.equivMapOfInjective m hm _).finrank_eq,
    ← (Submodule.equivMapOfInjective m hm V).finrank_eq] at hr
  dsimp only [U,V] at hr
  unfold dimension
  omega




theorem regular {I : Ideal B} (hI : Stable red d u I) {i : ℤ} {x : B}
    (hx : x ∈ part red d u i 0) (hc : ∀ y, x*y ∈ I → y ∈ I) (q : ℤ) (a : M) :
    dimension red d u (over I x) q a =
      dimension red d u I q a - dimension red d u I (q-i) a := by
  by_cases h : x = 0
  · have ha (y : B) : y ∈ I := hc y (by rw [h,zero_mul];exact I.zero_mem)
    rw [dimension_zero red d u (I := I) (fun y _ => ha y),dimension_zero red d u (I := I) (fun y _ => ha y),
      dimension_zero red d u (I := over I x) (fun y _ => Submodule.mem_sup_left (ha y)),sub_zero]
  have he : under I x = I :=
    le_antisymm (fun _ hy => hc _ (mem_under.mp hy)) (fun _ hy => mem_under.mpr (I.mul_mem_left _ hy))
  have hr := recurrence red d u hI hx h q a
  rw [he,sub_zero] at hr
  omega

theorem dim_bot (q : ℤ) (a : M) :
    dimension red d u ⊥ q a = finrank K (part red d u q a) := by
  have hz : sub red d u ⊥ q a = ⊥ :=
    eq_bot_iff.mpr fun _ h => (Submodule.mem_bot _).mpr (Ideal.mem_bot.mp h.2)
  rw [dimension,hz,finrank_bot,Nat.cast_zero,sub_zero]

theorem neg_dim (I : Ideal B) {q : ℤ} (hq : q < 0) (a : M) :
    dimension red d u I q a = 0 := by
  apply dimension_zero
  intro x hx
  rw [zero_below red d u hq,Submodule.mem_bot] at hx
  rw [hx]
  exact I.zero_mem


end Residue
end Rational

end
end PhaseTwo.ManuscriptDegrees
