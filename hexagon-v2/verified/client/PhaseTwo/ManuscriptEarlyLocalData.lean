import PhaseTwo.ManuscriptEarlyLocalGaugeMap
import PhaseTwo.ManuscriptEarlyLocalOrigin
import PhaseTwo.RepLieAmbient
import CharTwo.LocalLaw

/-! # The precise regular-germ hypothesis of Proposition 4.3 -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Slice
open CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep Germ Stabilization CharTwo.Local.Pairs MvPolynomial

variable {W J : Type} [AddCommGroup W] [Module K W] [Fintype J]
  [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {y : G.lie}
  {hy : G.rsq y = 0} {P : Law K W J}

/-- The pointed germ in (4.3), with its differential landing in the kernel
and inducing a bijection after passage to the quotient by the image.
No chart on the ambient Lie algebra or on any of the three spectra is assumed. -/
structure Data (hy : G.rsq y = 0) (P : Law K W J) where
  pull : G.Q →ₐ[K] RingAt (O K J)
  point : (Germ.eval (O K J)).comp pull = G.model.atVector y
  chain : ∀ a, pull (G.polyD.d a) = (Germ.differential (O K J) P.D).d (pull a)
  rep : W →ₗ[K] G.lie
  deriv : ∀ v : tangentSpace (O K J),
    (tangent (O K J) v).val.comp (G.vector pull) = (rep (coordDir P.basis v)).val.lin
  ker : ∀ w, G.model.ad y (rep w) = 0
  disj : ∀ w, rep w ∈ orbitImage y → w = 0
  gen : (G.model.ad y).ker ≤ orbitImage y ⊔ rep.range

variable (s : Data hy P)

def linear : LieSpace y W →ₗ[K] G.lie :=
  (orbitImage y).subtype.coprod (s.rep.coprod (adSection hy))

theorem linear_apply (a : orbitImage y) (w : W) (b : orbitImage y) :
    linear s (a,w,b) = a.val + (s.rep w + adSection hy b) := rfl

theorem linear_ad (a : orbitImage y) (w : W) (b : orbitImage y) :
    G.model.ad y (linear s (a,w,b)) = b.val := by
  have h : G.model.ad y a.val = 0 := (G.centralizerOperator y hy).image_le a.property
  rw [linear_apply,map_add,map_add,adSection_ad,h,s.ker,zero_add,zero_add]

theorem linear_bijective : Function.Bijective (linear s) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,w,b⟩ h
    have hb : b = 0 := Subtype.ext ((linear_ad s a w b).symm.trans
      ((congrArg (G.model.ad y) h).trans (map_zero _)))
    subst b
    rw [linear_apply,map_zero,add_zero] at h
    have hw : w = 0 := s.disj w (by
      rw [add_eq_zero_iff_neg_eq.mp h |>.symm]
      exact (orbitImage y).neg_mem a.property)
    subst w
    rw [map_zero,add_zero] at h
    have ha : a = 0 := Subtype.ext h
    subst a
    rfl
  intro t
  let b := (G.model.ad y).rangeRestrict t
  have hm : t - adSection hy b ∈ LinearMap.ker (G.model.ad y) := by
    rw [LinearMap.mem_ker,map_sub,adSection_ad,sub_eq_zero]
    rfl
  obtain ⟨a,ha,_,⟨w,rfl⟩,he⟩ := Submodule.mem_sup.mp (s.gen hm)
  refine ⟨(⟨a,ha⟩,w,b),?_⟩
  rw [linear_apply,← add_assoc]
  exact (congrArg (· + adSection hy b) he).trans (sub_add_cancel _ _)

end Slice

end
end PhaseTwo.Manuscript.Local
