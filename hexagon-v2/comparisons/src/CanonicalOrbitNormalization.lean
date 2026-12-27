import CanonicalOrbitChange

/-!
# A comparison independent of the perfect functional

For one finite polynomial presentation the isomorphism to the dual of
top multiderivations is characterized on every perfect functional. It
sends each to the form taking value one on its own Cartier symbol.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Injective
open PhaseTwo.ManuscriptVolume (Perfect)
open PhaseTwo.ManuscriptPicard (poly canonical)
open Commutator
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K R σ : Type} [Field K] [IsAlgClosed K] [CharP K 2]
    [CommRing R] [CharP R 2] [Fintype σ] [Algebra (MvPolynomial σ K) R]
    {f g : R →ₗ[MvPolynomial σ K] MvPolynomial σ K} {b : R} {D : ℕ}

variable [Algebra K R]

theorem normalized_volume (hf : Perfect f) (ho : Order (squared (operator hf)) D)
    (J : poly K (Fin D) R) (hJ : J.val = symbol (squared (operator hf)) D)
    (hB : Function.Bijective (fun a : R => a • J)) :
    ∃! Φ : Coind (MvPolynomial σ K) R (MvPolynomial σ K) ≃ₗ[R] canonical K (Fin D) R,
      ∀ g : R →ₗ[MvPolynomial σ K] MvPolynomial σ K, ∀ hg : Perfect g,
        ∃ P : poly K (Fin D) R, P.val = symbol (squared (operator hg)) D ∧
          ∀ a : R, Φ (hg.equiv a) P = a := by
  let Φ := hf.equiv.symm.trans (volumeEquiv hB)
  have hΦ (a : R) : Φ (hf.equiv a) J = a := by
    rw [show Φ = hf.equiv.symm.trans (volumeEquiv hB) from rfl,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply,volumeEquiv_apply]
  refine ⟨Φ,?_,?_⟩
  · intro g hg
    obtain ⟨b,hb,_⟩ := hf g
    have h (z : R) : g z = f (z*b) := by rw [← hb,mul_comm]
    obtain ⟨u,rfl⟩ := change_unit hf hg h
    let P : poly K (Fin D) R := (↑(u⁻¹) : R) • J
    have hp : (u:R) • P = J := by
      change (u:R) • ((↑(u⁻¹) : R) • J) = J
      rw [smul_smul,Units.mul_inv,one_smul]
    refine ⟨P,funext (fun s => ?_),fun a => ?_⟩
    · apply u.mul_right_inj.mp
      change ((u:R) • P).val s = _
      rw [hp,hJ,symbol_change hf hg h ho]
    have he : hg.equiv a = hf.equiv (a*(u:R)) := by
      refine Coind.ext fun z => ?_
      rw [hg.equiv_apply,hf.equiv_apply,h,mul_assoc]
    apply u.mul_right_inj.mp
    rw [he,← smul_eq_mul,← map_smul,hp,hΦ,mul_comm]
  intro Ψ hΨ
  obtain ⟨P,hP,h⟩ := hΨ f hf
  have hp : P = J := Subtype.ext (hP.trans hJ.symm)
  subst P
  apply LinearEquiv.ext
  intro z
  obtain ⟨a,rfl⟩ := hf.equiv.surjective z
  exact form_ext hB ((h a).trans (hΦ a).symm)

#print axioms CanonicalOrbit.normalized_volume

end CanonicalOrbit
