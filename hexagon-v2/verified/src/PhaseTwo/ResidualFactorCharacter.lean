import PhaseTwo.ResidualFactorSquare

/-!
# Characters of the inverted coordinates

On the maximal torus, applying the second projection after the
difference squares that coordinate. The corresponding global functions
therefore have regular square roots.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

namespace CocharacterForm

variable (c : CocharacterForm F w π ρ)

def bProjection : F.Y →ₗ[ℤ] CharTwo.Lattice (s-a_w w) :=
  (selectTwo c.split).comp (selectTwo c.combined.symm)

omit [Algebra K R] in
theorem bProjection_units (t : Fin F.rank → Rˣ) :
    pushUnits R c.bProjection t = ((c.equivUnits R).symm t).2.2 := by
  rw [bProjection,pushUnits_comp]
  rfl

theorem bProjection_regular (U : N.Torus F.rank) (t : TorusPoints K F.rank)
    (i : Fin (s-a_w w)) :
    (U.τ t).eval (U.charLift (dualMap c.bProjection (unitVector i))) =
      (((c.equivUnits K).symm t).2.2 i : K) := by
  rw [U.charLift_eval,← bProjection_units,pushUnits_apply]
  congr 1
  exact Finset.prod_congr rfl (fun j _ => by rw [dualMap,pair_unit])

end CocharacterForm

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K B]
    {δ : Fin s → Bˣ} (c : CocharacterForm F w π ρ)

omit [CharP K 2] [Algebra.FiniteType K B] in
theorem Difference.restriction (hd : Difference S θ δ)
    (z : TorusPosition F w π U S θ) (h : Anti F w n hs) (p : Plus F w n hρ)
    (x : Fin r → Rˣ) (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    evalUnits (U.splitMap.hom R (c.equivUnits R (x,a,b))) δ = (c.splitUnits R).symm (a,b^2) := by
  apply S.splitMap_closed.1 R
  rw [hd]
  exact z.difference h p c x a b

theorem Difference.b_square (hd : Difference S θ δ)
    (z : TorusPosition F w π U S θ) (h : Anti F w n hs) (p : Plus F w n hρ)
    (f : Factors H S θ) (red : N.Reductive) (i : Fin (s-a_w w)) :
    ∃ v : Bˣ, v ^ 2 = (c.splitUnits B δ).2 i := by
  let χ := (c.splitUnits B δ).2 i
  have he (x : N.Point K) : x.eval χ.val = ((c.splitUnits K (evalUnits x δ)).2 i : K) := by
    exact congrArg (fun q => (q.2 i : K)) (c.splitUnits_natural x.eval.toRingHom δ)
  have hm (x y : N.Point K) : (x*y).eval χ.val = x.eval χ.val * y.eval χ.val := by
    rw [he,he,he,hd.mul f (N.separating_of_smooth red.smooth),map_mul]
    rfl
  let b := U.charLift (dualMap c.bProjection (unitVector i))
  have hb (t) : (U.τ t).eval χ.val = ((U.τ t).eval b)^2 := by
    rw [he,show b = _ from rfl,c.bProjection_regular]
    obtain ⟨⟨x,a,q⟩,rfl⟩ := (c.equivUnits K).surjective t
    have hr := hd.restriction c z h p x a q
    rw [U.splitMap_ground] at hr
    rw [hr,MulEquiv.apply_symm_apply,MulEquiv.symm_apply_apply]
    exact Units.val_pow_eq_pow_val _ _
  obtain ⟨v,hv⟩ := character_square red z.maximal χ hm b hb
  exact ⟨v,Units.ext ((Units.val_pow_eq_pow_val _ _).trans hv)⟩

end
end PhaseTwo.Residual

