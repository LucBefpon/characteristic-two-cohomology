import CharTwo.SymbolExtremeOrbit

/-!
# Integrating a general nonzero adjoint character

This construction precedes any support or dimension bound. Each
weight vector admits a polynomial path with the prescribed velocity
and torus scaling, without an additivity requirement.
-/
namespace CharTwo.AffineGroup.Flag
open Point Path Polynomial
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {a : F.P} {v : G.lie}

structure WeightPath (F : G.Flag) (a : F.P) (v : G.lie) where
  path : G.Point K[X]
  scaled : Scaled F a path
  coeff : ∀ b, (path.eval b).coeff 1 = v.val.lin b

namespace WeightPath
variable [Infinite K] (p : F.WeightPath a v) {B : Subgroup (G.Point K)}

theorem inside (h : ∀ c, specializeAt c p.path ∈ B) : v ∈ subgroupLie B := by
  intro b hb
  have he : p.path.eval b = 0 := by
    apply Polynomial.funext
    intro c
    rw [← specializeAt_eval,hb _ (h c),eval_zero]
  rw [← p.coeff,he,coeff_zero]

theorem conjugated {g : G.Point K} (h : ∀ c, g⁻¹*specializeAt c p.path*g ∈ B) :
    localAd g⁻¹ v ∈ subgroupLie B := by
  intro b hb
  have he : p.path.eval ((conjugate g).pull b) = 0 := by
    apply Polynomial.funext
    intro c
    rw [← specializeAt_eval,← Hom.point_eval,conjugate_at,hb _ (h c),eval_zero]
  rw [localAd,inv_inv,Hom.tangent_apply,← p.coeff,he,coeff_zero]

include p in
theorem weight : F.T.Weight a v := by
  have he : tangent p.scaled (by decide : 0 < 1) (first_flat _) = v := by
    apply Subtype.ext
    exact Dual.ext (p.coeff)
  have hw := tangent_weight p.scaled (by decide : 0 < 1) (first_flat _)
  rw [he,Nat.cast_one,one_smul] at hw
  exact hw

end WeightPath

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

def Data.weightPath (d : F.Data) (red : G.Reductive) (ha : a ≠ 0) (hw : F.T.Weight a v) :
    F.WeightPath a v := by
  have hv : v ∈ subgroupLie (⊤ : Subgroup (G.Point K)) := by
    intro b hb
    have he : b = 0 := G.separating_of_smooth red.smooth fun g => by rw [hb g trivial,map_zero]
    rw [he,map_zero]
  let h := d.formalPath le_top (red.connected K) hv hw
  exact ⟨h.choose.path d ha,h.choose.scaled d ha,fun b => by rw [h.choose.coeff,h.choose_spec]⟩

end
end CharTwo.AffineGroup.Flag
