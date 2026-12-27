import PhaseTwo.ManuscriptSpringerWeight
import PhaseTwo.ManuscriptBoundRoot

/-!
# Normalized root curves have coefficients in the field of the torus
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

namespace Descent
open CharTwo.AffineGroup.Point Algebra.TensorProduct Polynomial
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path PhaseTwo.Manuscript.Forms
open scoped Polynomial
variable {D : IntermediateField K L} {F : (G.extendField L).Flag} {d : F.Data}
    {b : F.P} {y : (G.extendField L).Point L} {P : (G.extendField L).Point L[X]}

open PhaseTwo.ManuscriptBound
variable [IsAlgClosed L] [Algebra.FiniteType K A] [IsDomain (L ⊗[K] A)]
    {v w : (G.extendField L).lie} {a : A}

theorem weight_zero (g : Geometry d) (hb : b ∈ d.roots)
    (hv : F.T.Weight b (localAd y⁻¹ v)) (ha : v.val.lin ((1:L) ⊗ₜ[K] a) ≠ 0)
    (hn : 0 < n) (hw : F.T.Weight ((n:ℤ) • b) (localAd y⁻¹ w))
    (hz : n = 1 → w.val.lin ((1:L) ⊗ₜ[K] a) = 0) : w = 0 := by
  have ha' : localAd y⁻¹ v ≠ 0 := by
    intro he
    apply ha
    have hh : v = 0 := (localAdEquiv y⁻¹).injective (he.trans (map_zero _).symm)
    rw [hh]
    rfl
  apply (localAdEquiv y⁻¹).injective
  rw [map_zero]
  change localAd y⁻¹ w = 0
  by_cases he : n = 1
  · obtain ⟨_,_,_,_,_,_,e⟩ := extremeOrbit d g.central
    rw [he,Nat.cast_one,one_smul] at hw
    obtain ⟨c,hc⟩ := spans e g ((d.mem_signedRoots _).mpr (Or.inl hb)) ha' hv hw
    have hh : w = c • v := (localAdEquiv y⁻¹).injective (hc.trans (map_smul (localAd y⁻¹) c v).symm)
    have h := hz he
    rw [hh] at h
    change c * v.val.lin ((1:L) ⊗ₜ[K] a) = 0 at h
    rw [hc,(mul_eq_zero.mp h).resolve_right ha,zero_smul]
  exact g.support.multiple g.reduced hb n (by omega) _ hw

theorem coefficients [Infinite D] (g : Geometry d) (hb : b ∈ d.roots) (hD : Split D F y)
    (hs : Transforms (F := F) b y P) (hP : specializeAt 0 P = 1)
    (hv : F.T.Weight b (localAd y⁻¹ v)) (ha : v.val.lin ((1:L) ⊗ₜ[K] a) ≠ 0)
    (h₁ : (P.eval ((1:L) ⊗ₜ[K] a)).coeff 1 = 1) (n : ℕ) (z : A) :
    (P.eval ((1:L) ⊗ₜ[K] z)).coeff n ∈ D := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn,zero_coordinate hP]
      exact D.algebraMap_mem _
    have h : Lower D P n := fun w i hi => ih i hi w
    apply detect
    intro ℓ hℓ
    have hp := Nat.pos_of_ne_zero hn
    have he := eigenspace hD hs ℓ hℓ hP hp h
    have hw := weight_zero g hb hv ha hp he (fun hj => by
      rw [read _ _ _ _ _ (plain D a),hj,h₁,hℓ])
    rw [← read _ hℓ hP hp h (plain D z),hw]
    rfl

end Descent

end
end PhaseTwo.ManuscriptSpringer
