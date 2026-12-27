import PhaseTwo.NormalizeCompanion

/-!
# A deformation preserving each torus conjugate

The companion acts trivially on the image of 1−w in the torus.
Equivariance and injectivity of integration propagate this commutation
to its entire one-parameter subgroup.
-/
namespace PhaseTwo.Normalize
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B S R : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] {i : B →ₐ[K] S}

open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction S}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.Rep
variable [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Lattice
variable {n z m : G.Point K}

theorem companion_centralizes (red : G.Reductive) (hd : Negative d)
    (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    (h : Commute n m) (hz : F.Implements (n*m) d.w₀.toLinearMap)
    {t : G.Point K} (ht : t ∈ F.T.τ.range) : Commute (t*n*t⁻¹) m := by
  have hm : F.Implements m (d.w₀.trans w).toLinearMap := by
    have h' := hn.mul hz
    rw [← mul_assoc,inv_eq_iff_mul_eq_one.mp hi,one_mul] at h'
    exact h'
  have hc : Commute (t * (n⁻¹ * t * n)⁻¹) m := by
    apply Subgroup.mem_centralizer_singleton_iff.mp
    apply fixed_iff.mpr
    obtain ⟨a,rfl⟩ := ht
    obtain ⟨u,hu,he⟩ := hn a
    rw [hu,← map_inv,← map_mul]
    obtain ⟨b,hb,hb'⟩ := hm (a*u⁻¹)
    rw [hb]
    apply congrArg F.T.τ
    apply Lattice.character_separates_points
    intro i
    have hsq := w.symm_apply_apply (d.w₀ i)
    rw [action_involutive hn hi] at hsq
    have hc' := longest_sum_fixed red hd hn hz i
    rw [map_add] at hc'
    have he' : w (d.w₀ i) + -d.w₀ i = i + -w i := by
      calc
        _ = (w i + w (d.w₀ i)) + -d.w₀ i + -w i := by abel
        _ = _ := by rw [hc']; abel
    rw [← hb',LinearEquiv.coe_coe,LinearEquiv.trans_apply,character_mul,character_inv,
      ← he,LinearEquiv.coe_coe,hsq,character_mul,character_inv,← he,LinearEquiv.coe_coe,
      ← character_neg,← character_add,he',character_add,character_neg]
  have he : t * (n⁻¹ * t * n)⁻¹ * n = t * n * t⁻¹ := by
    rw [mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,mul_assoc,mul_assoc,
      inv_eq_iff_mul_eq_one.mp hi,mul_one,hi,mul_assoc]
  rw [← he]
  exact hc.mul_left h

theorem line_commutes (red : G.Reductive) (u : Null G)
    {y : G.Point K} (h : Commute y (expPoint red u).val) (t : K) :
    Commute y (line red u t) := by
  have he : tr u y = u := by
    apply (expEquiv red).injective
    apply Subtype.ext
    exact (expPoint_equivariant red y u).trans (by rw [h.eq,mul_inv_cancel_right]; rfl)
  have ht := line_translate red u y t
  rw [he] at ht
  exact (eq_mul_inv_iff_mul_eq.mp ht).symm

theorem companion_line (red : G.Reductive) (hd : Negative d)
    (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    (hz : F.Implements z d.w₀.toLinearMap) (hj : z⁻¹ = z) :
    ∃ u : Null G, IsConj (n * line red u 1) z ∧
      ∀ (t : G.Point K), t ∈ F.T.τ.range → ∀ c : K, Commute (t*n*t⁻¹) (line red u c) := by
  obtain ⟨m,hm,h,hz'⟩ := commuting_lift red hd hn hi hz hj
  have hm' : m^2 = 1 := by rw [sq]; exact inv_eq_iff_mul_eq_one.mp hm
  obtain ⟨u,hu⟩ := (expEquiv red).surjective ⟨m,hm'⟩
  have he : (expPoint red u).val = m := congrArg Subtype.val hu
  have hl : line red u 1 = m := by
    rw [line,show scale u 1 = u from Subtype.ext (one_smul _ _),he]
  refine ⟨u,?_,fun t ht c => line_commutes red u ?_ c⟩
  · rw [hl]
    exact conjugate_lifts red d hz' hz (by rw [mul_inv_rev,hm,hi,h.eq]) hj
  rw [he]
  exact companion_centralizes red hd hn hi h hz' ht

end
end PhaseTwo.Normalize
