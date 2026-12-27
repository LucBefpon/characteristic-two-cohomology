import PhaseTwo.ManuscriptEarlySpecialByInvariants
import PhaseTwo.ResidualHopf

/-! # Coproduct of the scalar invariants -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

open scoped TensorProduct
namespace ByScalars
variable (K) (h : p ∣ n+1) [Algebra K R]

omit [NeZero n] [CharP K 2] [IsAlgClosed K] in
theorem left_eval (g : (group K n).Point R) (x : (group K n).Point K) (a : Coord K n) :
    g.eval (CharTwo.slice x.eval.toLinearMap ((group K n).Δ a)) = (base R x * g).eval a := by
  rw [Point.mul_eval]
  generalize (group K n).Δ a = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add,map_add,map_add,hs,ht]
  | tmul a b =>
    rw [CharTwo.slice_tmul,map_smul,Algebra.smul_def,Algebra.TensorProduct.productMap_apply_tmul]
    rfl

omit [NeZero n] [CharP K 2] [IsAlgClosed K] in
theorem right_eval (g : (group K n).Point R) (x : (group K n).Point K) (a : Coord K n) :
    g.eval (Bar.FiniteGroup.slice x.eval.toLinearMap ((group K n).Δ a)) = (g * base R x).eval a := by
  rw [Point.mul_eval]
  generalize (group K n).Δ a = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add,map_add,map_add,hs,ht]
  | tmul a b =>
    rw [Bar.FiniteGroup.slice_simple,map_smul,Algebra.smul_def,
      Algebra.TensorProduct.productMap_apply_tmul,mul_comm]
    rfl

include h in
theorem delta_mem (a : fixed K n p) :
    (group K n).Δ a.val ∈ (Algebra.TensorProduct.map (fixed K n p).val (fixed K n p).val).range := by
  let i := (fixed K n p).val.toLinearMap
  obtain ⟨f,hf⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have he (b : Coord K n) (hb : b ∈ fixed K n p) : (i.comp f) b = b :=
    congrArg i (LinearMap.congr_fun hf ⟨b,hb⟩)
  refine ⟨TensorProduct.map f f ((group K n).Δ a.val),?_⟩
  change TensorProduct.map i i _ = _
  rw [← LinearMap.comp_apply,← TensorProduct.map_comp]
  apply PhaseTwo.Residual.projected ((group K n).separating_of_smooth (reductive K n).smooth)
  · intro x
    apply he
    intro D _ _ g u hu
    rw [left_eval,left_eval,← mul_assoc,a.property D _ u hu]
  intro x
  apply he
  intro D _ _ g u hu
  rw [right_eval,right_eval,mul_assoc,scale_central K u (powered h hu),← mul_assoc,a.property D _ u hu]

end ByScalars

end
end PhaseTwo.Manuscript.Special
