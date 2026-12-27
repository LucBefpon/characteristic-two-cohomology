import CharTwo.SymbolPGLGroup
import CharTwo.SymbolPGLFlat

/-! # Fibers and the full group scheme kernel of the central cover -/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup
variable (K : Type) [Field K] [CharP K 2]
variable {R : Type} [CommRing R] [Algebra K R]

theorem point_q (z : (S K).Point R) (i j : I) :
    ((projection K).point z).eval (q K i j) = z.eval (x K i) * z.eval (x K j) :=
  map_mul z.eval (x K i) (x K j)

/-- The relation on SL₂ represented by the fiber product over the even
ring is precisely scaling by a unique μ₂-valued point, over any base. -/
theorem same_fiber (z w : (S K).Point R) :
    (projection K).point z = (projection K).point w ↔
    ∃! t : R, t^2 = 1 ∧ ∀ i, w.eval (x K i) = t * z.eval (x K i) := by
  constructor
  · intro h
    have hq (i j : I) : w.eval (x K i) * w.eval (x K j) = z.eval (x K i) * z.eval (x K j) := by
      rw [←point_q,←point_q,h]
    let t := w.eval (x K ia) * z.eval (x K ie) - w.eval (x K ib) * z.eval (x K ic)
    have hd : z.eval (x K ia) * z.eval (x K ie) - z.eval (x K ib) * z.eval (x K ic) = 1 := by
      rw [←map_mul,←map_mul,←map_sub,show x K ia * x K ie - x K ib * x K ic = 1 from
        SL2.det_relation K,map_one]
    have hw (i : I) : w.eval (x K i) = t * z.eval (x K i) := by
      have hd' : w.eval (x K ia) * w.eval (x K ie) - w.eval (x K ib) * w.eval (x K ic) = 1 := by
        rw [hq,hq,hd]
      dsimp only [t]
      rw [sub_mul,mul_assoc,mul_assoc,←hq,←hq,←mul_assoc,←mul_assoc,←sub_mul,hd',one_mul]
    have he (r : R) (hr : ∀ i, w.eval (x K i) = r * z.eval (x K i)) : r = t := by
      dsimp only [t]
      rw [hr,hr,mul_assoc,mul_assoc,←mul_sub,hd,mul_one]
    refine ⟨t,⟨?_,hw⟩,fun r hr => he r hr.2⟩
    have e : w.eval (x K ia) * w.eval (x K ie) - w.eval (x K ib) * w.eval (x K ic) = 1 := by
      rw [hq,hq,hd]
    rw [hw,hw,hw,hw,mul_mul_mul_comm,mul_mul_mul_comm t (z.eval (x K ib)),
      ←mul_sub,hd,mul_one] at e
    exact (pow_two _).trans e
  · rintro ⟨t,⟨ht,he⟩,_⟩
    apply Point.ext
    apply hom_ext
    intro i j
    rw [point_q,point_q,he,he,mul_mul_mul_comm t,←pow_two,ht,one_mul]

theorem kernel (z : (S K).Point R) :
    (projection K).point z = 1 ↔
    ∃! t : R, t^2 = 1 ∧ ∀ i j : Fin 2, SL2.points K R z i j = t * (1 : SL2.Mat R) i j := by
  rw [←map_one ((projection K).point (R := R)),eq_comm,same_fiber]
  have h (i : I) : (1 : (S K).Point R).eval (x K i) = (1 : SL2.Mat R) i.1 i.2 := by
    rw [x,←SL2.points_entry,map_one]
  simp only [h,SL2.points_entry,Prod.forall,x]

theorem point_injective [IsReduced R] :
    Function.Injective ((projection K).point (R := R)) := by
  intro z w e
  obtain ⟨t,⟨ht,he⟩,_⟩ := (same_fiber K z w).mp e
  have ht' : t + 1 = 0 := IsNilpotent.eq_zero
    ⟨2,by rw [AffineGroup.add_sq K,ht,one_pow,twice K]⟩
  have he' : t = 1 := add_right_cancel (ht'.trans (twice K (1 : R)).symm)
  apply Point.ext
  apply SL2.hom_ext
  intro i j
  exact (show w.eval (x K (i,j)) = z.eval (x K (i,j)) by rw [he,he',one_mul]).symm

end
end CharTwo.PGL2
