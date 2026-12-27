import PhaseTwo.NormalizePath

/-!
# Specialization of the stationarity condition

A rational function on the full involution locus with a regular square
restricts to a stationary function on the smaller orbit. The cancellation
argument works without a normality assumption on that locus.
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

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.Rep
variable [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P}

open Polynomial
open _root_.PhaseTwo.DefectGood
open scoped TensorProduct

theorem field_at (red : G.Reductive) (x u : Null G) (g : G.Point K)
    (h : ∀ t ∈ F.T.τ.range, ∀ c : K, family red x u g t c ^ 2 = 1)
    {a : A} {b f r : G.Involutions} (he : a^2 = groupPull red x b) (hr : f^2 = r^2*b)
    (hr₁ : involutionEval (family red x u g 1 1) (h 1 F.T.τ.range.one_mem 1) r ≠ 0)
    (v : toralFixed F (expPoint red x).val) : g.eval (Cartier.field G v.val a) = 0 := by
  obtain ⟨p,hp⟩ := family_polynomial red x u g f
  obtain ⟨q,hq⟩ := family_polynomial red x u g r
  obtain ⟨s,hs⟩ := family_polynomial red x u g b
  let ev (t : G.Point K) := (conjugates red x t).eval.toRingHom
  let U (t : G.Point K) := p.map (ev t)
  let V (t : G.Point K) := q.map (ev t)
  let W (t : G.Point K) := s.map (ev t)
  have hu (t : G.Point K) (ht : t ∈ F.T.τ.range) : U t ^ 2 = V t ^ 2 * W t := by
    apply Polynomial.funext
    intro c
    dsimp only [U,V,W,ev]
    rw [eval_pow,eval_mul,eval_pow,hp t c (h t ht c),hq t c (h t ht c),hs t c (h t ht c),
      ← map_pow,hr,map_mul,map_pow]
  have hw (t : G.Point K) (ht : t ∈ F.T.τ.range) :
      (W t).eval 0 = t.eval (G.regularL g⁻¹ a) ^ 2 := by
    have hh : t.eval (G.regularL g⁻¹ a) = (g*t).eval a := by
      rw [← G.regular_apply,G.regular_left,inv_inv]; rfl
    rw [hh,← map_pow,he,groupPull_apply]
    refine (hs t 0 (h t ht 0)).trans ?_
    exact congrArg (fun y : {z : G.Point K // z^2=1} => G.involutionPoints.symm y b)
      (Subtype.ext (family_zero red x u g t))
  have ht : ∃ t ∈ F.T.τ.range, (V t).eval 1 ≠ 0 :=
    ⟨1,F.T.τ.range.one_mem,fun hz => hr₁ ((hq _ _ (h 1 F.T.τ.range.one_mem 1)).symm.trans hz)⟩
  obtain ⟨m,hm,u',hu',hne⟩ := first_term _ _ ht
  have h0 := field_cancel (F := F) red v.property.1
    (coeff_fixed red x p m v.property.2) (coeff_fixed red x q m v.property.2)
    ⟨u',hu',fun hz => hne ((coeff_orbit red x q m u').trans hz)⟩
    (z := G.regularL g⁻¹ a) (by
      intro t ht'
      rw [← coeff_orbit,← coeff_orbit]
      exact lowest (hu t ht') (hm t ht') (hw t ht'))
  rw [Cartier.commute (G.separating_of_smooth red.smooth),← G.regular_apply,G.regular_left,
    inv_inv,mul_one] at h0
  exact h0

theorem longest_translates (red : G.Reductive) (hd : Negative d) {n : G.Point K}
    (hn : F.Implements n d.w₀.toLinearMap) (hi : n⁻¹ = n)
    {z : G.Point K} (hz : z^2 = 1) (hc : IsConj z n) (b : G.Involutions) (hb : b ≠ 0) :
    ∃ g, involutionEval z hz ((G.involutionAction red.smooth).act g b) ≠ 0 := by
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨hn',_,_,o⟩ := r.manuscript red
  have hc' := hc.trans (conjugate_cascade red r hn hi
    (fun a ha => hd a ((d.mem_signedRoots _).mpr (.inl ha))))
  obtain ⟨k,hk⟩ := isConj_iff.mp hc'
  have he := involutionEval_translate red.smooth hz hn' k hk
  by_contra! h
  apply hb
  apply o.group.locus_embedding
  rw [map_zero]
  apply G.separating_of_smooth red.smooth
  intro g
  rw [orbitAt_eval,he,AlgHom.comp_apply,← AlgHom.comp_apply ((G.involutionAction red.smooth).act k⁻¹),
    ← act_mul,h,map_zero]

end
end PhaseTwo.Normalize
