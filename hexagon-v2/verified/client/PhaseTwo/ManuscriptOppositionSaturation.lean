import PhaseTwo.ManuscriptOppositionCell

/-!
# The open contraction cell and its projective orbit

Part of the geometric input to Corollary 10.3 in arbitrary positive characteristic.
-/
namespace PhaseTwo.ManuscriptOpposition
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Torus
open CharTwo.Symbol PhaseTwo.ManuscriptPicard.Unipotent PhaseTwo.Manuscript.Forms
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} {π : Symbol.Action K (G.Point K) V}

open PhaseTwo.Manuscript CharTwo.Projective
variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

section
variable (T : G.Torus r) {η θ : Lattice r} {g : G.Point K}
    (hs : T.SelfCentralizing) (hr : T.RegularLine η) (sm : G.Smooth)
include hs hr sm

theorem cell_of_approaches (hg : T.Approaches g) : g ∈ T.cell η := by
  let P := T.half η
  let Q := T.half (-η)
  let D := ((P : Set (G.Point K)) * {g}) * (Q : Set (G.Point K))
  have hd : Parametrized D := ((T.half_closed η).parametrized.mul
    (Parametrized.singleton g)).mul (T.half_closed (-η)).parametrized
  have dense (a : A) (ha : ∀ x ∈ D, x.eval a = 0) : a = 0 := by
    apply PhaseTwo.Manuscript.Forms.dense (cell_directions T hs hr sm G.separating_of_reduced)
    rintro _ ⟨p,hp,q,hq,rfl⟩
    let b := G.regularL p⁻¹ (G.regularR q a)
    have he (x : G.Point K) : x.eval b = (p*x*q).eval a := by
      rw [← G.regular_apply]
      unfold b
      rw [G.regular_left,inv_inv,G.regular_right,G.regular_apply]
    have hb : G.ε b = 0 := by
      apply hg
      intro t ht
      rw [he]
      have hm : p*(t*g*t⁻¹)*q = (p*t*g)*(t⁻¹*q) := by simp only [mul_assoc]
      rw [hm]
      exact ha _ ⟨_,⟨_,P.mul_mem hp (T.torus_half _ ht),_,Set.mem_singleton _,rfl⟩,
        _,Q.mul_mem (T.torus_half _ (T.τ.range.inv_mem ht)) hq,rfl⟩
    have hh := he 1
    rw [Point.one_eval,Algebra.algebraMap_self_apply,mul_one] at hh
    exact hh.symm.trans hb
  obtain ⟨_,⟨p,hp,q,hq,he⟩,⟨_,⟨x,hx,_,rfl,rfl⟩,y,hy,rfl⟩⟩ := (T.cell_parametrized η).meet_ambient hd
    (fun _ h => PhaseTwo.Manuscript.Forms.dense (cell_directions T hs hr sm G.separating_of_reduced) h) dense
  exact ⟨_,P.mul_mem (P.inv_mem hx) hp,_,Q.mul_mem hq (Q.inv_mem hy),by
    dsimp only at he ⊢
    rw [mul_assoc x⁻¹,← mul_assoc p,he]
    simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel,mul_one]⟩

theorem cell_conjugate {n : G.Point K}
    (hn : ∀ t, t ∈ T.τ.range ↔ n⁻¹*t*n ∈ T.τ.range) (hg : g ∈ T.half θ) :
    n*g*n⁻¹ ∈ T.cell η := by
  obtain ⟨t,ht,u,hu,rfl⟩ := T.half_mem.mp hg
  have ht' : n*t*n⁻¹ ∈ T.τ.range := (hn _).mpr (by
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one];exact ht)
  obtain ⟨p,hp,q,hq,he⟩ := cell_of_approaches T hs hr sm
    (T.approaches_conjugate hn (T.rising_approaches hu))
  exact ⟨_,(T.half η).mul_mem (T.torus_half _ ht') hp,q,hq,by
    dsimp only at he ⊢
    rw [mul_assoc (n*t*n⁻¹),he];simp only [mul_assoc,inv_mul_cancel_left]⟩

end

variable {H P Q : Subgroup (G.Point K)} {z : V}

theorem cell_orbit_dense (reg : Flag.RegularCoefficients π)
    (hd : G.AllDirections ((Q : Set (G.Point K)) * (P : Set (G.Point K))))
    (n : G.Point K) (hq : ∀ q ∈ Q, n*q*n⁻¹ ∈ H)
    (hp : ∀ p ∈ P, n*p*n⁻¹ ∈ Projective.line π z) :
    vanish K (orbit (π.comp (Hull.incl H).point) z) ≤ vanish K (orbit π z) := by
  intro f hf
  rw [mem_vanish]
  rintro _ ⟨g,c,rfl⟩
  obtain ⟨a,ha⟩ := reg.line_polynomial z c f
  have hzero : (conjugate n⁻¹).pull a = 0 := by
    apply PhaseTwo.Manuscript.Forms.dense hd
    rintro _ ⟨q,hq',p,hp',rfl⟩
    obtain ⟨d,he⟩ := hp p hp'
    rw [← Hom.point_eval,conjugate_at,inv_inv,ha]
    apply mem_vanish.mp hf
    refine ⟨Hull.member H (hq q hq'),c*d,?_⟩
    rw [MonoidHom.comp_apply,Hull.incl_member,mul_smul,← map_smul (π (n*q*n⁻¹)) d z,← he,
      ← mul_apply_eq_comp,← map_mul]
    simp only [mul_assoc,inv_mul_cancel_left]
  have he := congrArg (n⁻¹*g*n).eval hzero
  rw [← Hom.point_eval,conjugate_at,inv_inv,map_zero,ha] at he
  simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using he

end
end PhaseTwo.ManuscriptOpposition
