import PhaseTwo.ManuscriptEarlyHullEvaluate

/-! # Product of projected orbits at the highest height -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

open AddMonoidAlgebra
variable {B : Type} [CommRing B] [Algebra K B] {X : G.AlgebraAction B}

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

theorem orbit_one (x : d.W X.rep m) (a : F.P) :
    (orbit red d X m 1 x).coeff a =
      if d.height a = m then (d.split X.rep).proj a x.val else 0 := by
  rw [orbit_coeff,value,LinearMap.comp_apply,inv_one,map_one,one_apply_eq_self]

theorem orbit_translate (g : G.Point K) (x : d.W X.rep m) :
    orbit red d X m g x = orbit red d X m 1
      ⟨X.act g⁻¹ x.val,d.W_act X x.property g⁻¹⟩ := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  rw [orbit_coeff,orbit_one,value,LinearMap.comp_apply,X.act_rep]

theorem orbit_single (x : d.W X.rep m) (hx : x.val ∈ d.weight X.rep a)
    (ha : d.height a = m) : orbit red d X m 1 x = single a x.val := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro b
  rw [orbit_one,coeff_single]
  by_cases hb : b = a
  · subst b
    rw [ite_eq_left ha,(d.split X.rep).proj_same hx,Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne hb,(d.split X.rep).proj_other hb hx,ite_self]

theorem orbit_lower (x : d.W X.rep m) (hx : x.val ∈ d.weight X.rep a)
    (ha : d.height a < m) : orbit red d X m 1 x = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro b
  rw [orbit_one]
  split
  · next hb =>
    rw [(d.split X.rep).proj_other (show b ≠ a by rintro rfl; exact ha.ne hb) hx]
    rfl
  rfl

theorem orbit_mul_weight (x : d.W X.rep m) (y : d.W X.rep n)
    (hi : x.val ∈ d.weight X.rep a) (hx : x.val ≠ 0)
    (hj : y.val ∈ d.weight X.rep b) (hy : y.val ≠ 0) :
    orbit red d X (m+n) 1 (d.Wprod X x y) =
      orbit red d X m 1 x * orbit red d X n 1 y := by
  have hxy : (d.Wprod X x y).val ∈ d.weight X.rep (a+b) := d.weight_mul X hi hj
  have hle := d.W_weight X.rep x.property hi hx
  have hle' := d.W_weight X.rep y.property hj hy
  rcases hle.lt_or_eq with h | h
  · rw [orbit_lower red x hi h,zero_mul,orbit_lower red _ hxy (by rw [height_add]; omega)]
  rcases hle'.lt_or_eq with k | k
  · rw [orbit_lower red y hj k,mul_zero,orbit_lower red _ hxy (by rw [height_add]; omega)]
  rw [orbit_single red x hi h,orbit_single red y hj k,single_mul_single,
    orbit_single red _ hxy (by rw [height_add,h,k]),Wprod_val]

theorem orbit_mul_one (x : d.W X.rep m) (y : d.W X.rep n) :
    orbit red d X (m+n) 1 (d.Wprod X x y) =
      orbit red d X m 1 x * orbit red d X n 1 y := by
  induction x using d.W_induction X with
  | zero =>
    rw [show d.Wprod X (0 : d.W X.rep m) y = 0 from Subtype.ext (zero_mul _),
      map_zero,map_zero,zero_mul]
  | add x z hx hz =>
    rw [show d.Wprod X (x+z) y = d.Wprod X x y + d.Wprod X z y from Subtype.ext (add_mul _ _ _),
      map_add,map_add,hx,hz,add_mul]
  | weight i x hi hx =>
    induction y using d.W_induction X with
    | zero =>
      rw [show d.Wprod X x (0 : d.W X.rep n) = 0 from Subtype.ext (mul_zero _),
        map_zero,map_zero,mul_zero]
    | add y z hy hz =>
      rw [show d.Wprod X x (y+z) = d.Wprod X x y + d.Wprod X x z from Subtype.ext (mul_add _ _ _),
        map_add,map_add,hy,hz,mul_add]
    | weight j y hj hy => exact orbit_mul_weight red x y hi hx hj hy

theorem orbit_mul (g : G.Point K) (x : d.W X.rep m) (y : d.W X.rep n) :
    orbit red d X (m+n) g (d.Wprod X x y) =
      orbit red d X m g x * orbit red d X n g y := by
  rw [orbit_translate,orbit_translate red g x,orbit_translate red g y,← orbit_mul_one]
  exact congrArg (orbit red d X _ 1) (Subtype.ext (map_mul _ _ _))

theorem orbit_unit (d : F.Data) (X : G.AlgebraAction B) (g : G.Point K) :
    orbit red d X 0 g ⟨1,d.W_one X⟩ = 1 := by
  rw [orbit_translate]
  have h : (⟨X.act g⁻¹ 1,d.W_act X (d.W_one X) g⁻¹⟩ : d.W X.rep 0) = ⟨1,d.W_one X⟩ :=
    Subtype.ext (map_one _)
  rw [h,orbit_single red _ (d.weight_one X) d.height_zero]
  rfl

end
end PhaseTwo.Manuscript.Hull
