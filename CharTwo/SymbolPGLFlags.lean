import CharTwo.SymbolPGLTransport
import CharTwo.SymbolPGLReductive
import CharTwo.SymbolRelativeDensity

/-!
# Flags matched across the central quotient

The proof of closedness in the forward direction uses the squares of
separating functions. The inverse on geometric points need not be regular.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup
variable (K : Type) [Field K] [CharP K 2]

theorem square_even (z : A K) : z^2 ∈ even K := by
  rw [mem_even,pow_two,odd_mul,twice K]

variable [IsAlgClosed K]

def pointsIso : PointIso (S K) (group K) where
  e := MulEquiv.ofBijective _ (point_bijective K K)
  pull := by
    intro Z h g hg
    obtain ⟨u,⟨n,a,c,e⟩,hn,he⟩ := h _ hg
    let f := (projection K).point (R := K)
    exact ⟨fun x => u (f x),⟨n,fun i => incl K (a i),c,fun x => e (f x)⟩,hn,fun _ hy => he _ hy⟩
  push := by
    let f := MulEquiv.ofBijective _ (point_bijective K K)
    intro Z h g hg
    obtain ⟨u,hu,hn,he⟩ := h (f.symm g) hg
    obtain ⟨z,hz⟩ := hu.represent
    let a : B K := ⟨z^2,square_even K z⟩
    have e (x : (group K).Point K) : x.eval a = (u (f.symm x))^2 := by
      rw [hz,←map_pow]
      exact congrArg (fun y : (group K).Point K => y.eval a) (f.apply_symm_apply x).symm
    refine ⟨fun x => x.eval a,⟨1,fun _ => a,fun _ => 1,fun _ => by simp⟩,?_,fun x hx => ?_⟩
    · change g.eval a ≠ 0
      rw [e];exact pow_ne_zero _ hn
    change x.eval a = 0
    rw [e,he _ hx,zero_pow (by decide : 2 ≠ 0)]

structure Matched (F : (S K).Flag) (J : (group K).Flag) : Prop where
  plus : J.plus = F.plus.map (projection K).point
  minus : J.minus = F.minus.map (projection K).point
  torus : J.T.τ.range = F.T.τ.range.map (projection K).point

attribute [local instance] finite_type SL2.finite_type

theorem match_SL (F : (S K).Flag) : ∃ J, Matched K F J := by
  obtain ⟨J,hp,hm,ht⟩ := (pointsIso K).flag
    ((S K).separating_of_smooth (SL2.reductive K).smooth)
    ((group K).separating_of_smooth (reductive K).smooth) F
  exact ⟨J,hp,hm,ht⟩

theorem match_PGL (J : (group K).Flag) : ∃ F, Matched K F J := by
  obtain ⟨F,hp,hm,ht⟩ := (pointsIso K).symm.flag
    ((group K).separating_of_smooth (reductive K).smooth)
    ((S K).separating_of_smooth (SL2.reductive K).smooth) J
  have he (U : Subgroup ((S K).Point K)) (V : Subgroup ((group K).Point K))
      (h : U = (pointsIso K).symm.sub V) : V = U.map (projection K).point := by
    change V = (pointsIso K).sub U
    rw [h,PointIso.symm_sub,OrderIso.apply_symm_apply]
  exact ⟨F,he _ _ hp,he _ _ hm,he _ _ ht⟩

end
end CharTwo.PGL2
