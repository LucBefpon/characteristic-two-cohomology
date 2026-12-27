import CharTwo.BarFiniteYonedaResult
import CharTwo.BarScalar
import CharTwo.DerivedScalarAction

/-! # Descending comparison diagrams on the normalized injective resolution -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_first finite_dist finiteAug

local notation "E" => G.extendField L
local notation "ε" => G.aug
local notation "θ" => AffineGroup.aug (G.extendField L)
local notation "F" => G.scalarDist L
local notation "κ" => G.barChange_semilinear L
variable (u : L →ₗ[K] K)

theorem coeff_scale (c : K) (z : C θ) :
    (κ).coeff u (algebraMap K L c • z) = c • (κ).coeff u z := by
  apply Cochain.ext
  intro l
  change u (algebraMap K L c * z (l.map (G.barChange L).into)) =
    c * u (z (l.map (G.barChange L).into))
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

def down (z : I θ) : I ε :=
  Coind.ofLin {
    toFun := fun a => (κ).coeff u (z (F a))
    map_add' := fun a b => by
      change (κ).coeff u (z.lin (F (a+b))) = _
      rw [map_add,map_add,map_add]
    map_smul' := fun c a => by
      change (κ).coeff u (z.lin (F (c • a))) = _
      rw [G.scalarDist_smul,map_smul,coeff_scale]
      rfl }

theorem down_apply (z : I θ) (a : G.Dist) :
    down G u z a = (κ).coeff u (z (F a)) := rfl

theorem down_add (z w : I θ) : down G u (z+w) = down G u z + down G u w :=
  Coind.ext fun a => map_add ((κ).coeff u) (z (F a)) (w (F a))

theorem down_act (a : G.Dist) (z : I θ) : down G u (F a • z) = a • down G u z := by
  apply Coind.ext
  intro b
  rw [down_apply,Coind.act_apply,Coind.act_apply,down_apply,map_mul (G.scalarDist L)]

theorem coeff_piece {z : C θ} {n : ℕ} (hz : z ∈ piece L (V θ) n) :
    (κ).coeff u z ∈ piece K (V ε) n := by
  apply mem_piece.mpr
  intro l hl
  rw [Change.Semilinear.coeff_apply,mem_piece.mp hz _ (by rwa [List.length_map]),map_zero]

theorem down_term {z : I θ} {n : ℕ} (hz : z ∈ term θ n) :
    down G u z ∈ term ε n :=
  fun a => coeff_piece G u ((mem_term θ).mp hz (F a))


theorem down_last (z : I θ) (a : G.Dist) :
    (κ).coeff u (endValue θ z (F a)) = endValue ε (down G u z) a := by
  apply Cochain.ext
  intro l
  induction l using List.reverseRecOn with
  | nil => exact map_zero u
  | append_singleton l y _ =>
    rw [Change.Semilinear.coeff_apply,List.map_append,List.map_singleton,endValue_last,
      endValue_last,down_apply,Change.Semilinear.coeff_apply,map_mul (G.scalarDist L)]
    rfl

theorem down_d (z : I θ) : down G u (δ θ z) = δ ε (down G u z) := by
  apply Coind.ext
  intro a
  rw [down_apply,δ_apply,map_add,down_last,δ_apply,down_apply,Change.Semilinear.coeff_d]

theorem down_embed (z : C θ) : down G u (embed θ z) = embed ε ((κ).coeff u z) := by
  apply Coind.ext
  intro a
  rw [down_apply,embed_apply,G.scalarDist_aug,coeff_scale,embed_apply]

end
end PhaseTwo.YonedaScalar
