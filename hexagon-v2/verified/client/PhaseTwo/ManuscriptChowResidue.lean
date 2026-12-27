import PhaseTwo.ManuscriptChowModel

/-!
# Every missing point has even residue degree
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Polynomial
variable [Algebra F A] [Algebra F[X] A] [IsScalarTower F F[X] A]
    {a b : F} {s : Fin 4 → A} {j : A} {D : Subalgebra F[X] A}

theorem Model.infinity [CharP F 2] (m : Model s j D)
    (ha : PurelyInsepQuadFormAniso a b) (hs : threefold a b s = 0)
    (c : F) (hc : c = 0 ∨ c = 1) (P : Ideal D) [P.IsMaximal] [Module.Finite F (D ⧸ P)]
    (ht : algebraMap F[X] D (X - C c) ∈ P) (hj : (⟨j,m.one⟩ : D) ∈ P) :
    Even (finrank F (D ⧸ P)) := by
  let := Ideal.Quotient.field P
  let d : D := ⟨j,m.one⟩
  let y : Fin 4 → D := fun i => ⟨j*s i,m.coord i⟩
  let f := Ideal.Quotient.mkₐ F P
  have hz : f d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
  have hpoly (x : F[X]) : f (algebraMap F[X] D x) = algebraMap F (D ⧸ P) (x.eval c) := by
    rw [← f.commutes,IsScalarTower.algebraMap_apply F F[X] D]
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub]
    obtain ⟨u,hu⟩ := (show X - C c ∣ x - C (x.eval c) from X_sub_C_dvd_sub_C_eval)
    change f (algebraMap F[X] D (x - C (x.eval c))) = 0
    rw [hu,map_mul,map_mul,show f (algebraMap F[X] D (X - C c)) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr ht,zero_mul]
  apply chowThreefold_infinity_no_odd_degree_point ha (f ∘ y)
  · intro h
    let W := (P.restrictScalars F[X]).map D.val.toLinearMap
    obtain ⟨r,hr,hW⟩ := m.span
    have hw : algebraMap F[X] A r ∈ W := hW W ⟨d,hj,rfl⟩ (fun i =>
      ⟨y i,Ideal.Quotient.eq_zero_iff_mem.mp (show f (y i) = 0 from congrFun h i),rfl⟩)
    obtain ⟨z,hz',he⟩ := hw
    have hh : z = algebraMap F[X] D r := Subtype.ext he
    have h₀ : f z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz'
    rw [hh,hpoly,map_eq_zero_iff _ (algebraMap F (D ⧸ P)).injective] at h₀
    rcases hc with rfl|rfl
    · exact hr.1 h₀
    exact hr.2 h₀
  have he : y 0^2 + algebraMap F D a * y 1^2 + algebraMap F D b * y 2^2 +
      algebraMap F D (a*b) * y 3^2 + d*y 0 = 0 := by
    apply Subtype.ext
    change (j*s 0)^2 + algebraMap F A a * (j*s 1)^2 + algebraMap F A b * (j*s 2)^2 +
      algebraMap F A (a*b) * (j*s 3)^2 + j*(j*s 0) = 0
    rw [← mul_zero (j^2),← hs]
    unfold threefold
    ring
  simpa only [map_add,map_mul,map_pow,AlgHom.commutes,hz,map_zero,zero_mul,add_zero,
    Function.comp_apply] using congrArg f he

end
end PhaseTwo.ManuscriptChow
