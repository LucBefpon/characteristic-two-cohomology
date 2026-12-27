import PhaseTwo.ManuscriptSteinbergLiftPoint

/-! # Normalizing a family of lines by a generically nonzero coordinate -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

open Polynomial
variable {L : Type} [Field L] [Algebra K L]

theorem inverse (j : (ι → K) →ₐ[K] L) {u : ι → K} (hu : j u ≠ 0) :
    j u⁻¹ = (j u)⁻¹ := by
  have he : u * u⁻¹ * u = u := by
    funext i
    change u i * (u i)⁻¹ * u i = u i
    exact mul_inv_mul_cancel _
  have hh := congrArg j he
  rw [map_mul,map_mul] at hh
  exact (mul_left_cancel₀ hu (show j u * j u⁻¹ = j u * (j u)⁻¹ by
    rw [mul_inv_cancel₀ hu]
    exact mul_right_cancel₀ hu (hh.trans (one_mul _).symm)))

theorem normalize [Module.Finite K M] (w : ι → M) (hw : ∀ i, w i ≠ 0)
    (j : (ι → K) →ₐ[K] L) (P : Subalgebra K L) (hv : ∀ z : L, z ∈ P ∨ z⁻¹ ∈ P) :
    ∃ (c : ι → K) (u : M →ₗ[K] K),
      (∀ f : pol K M, j (evaluate (c • w) f) ∈ P) ∧ j (evaluate (c • w) (coord u)) = 1 := by
  let r := read w j
  let I := {u : M →ₗ[K] K // r u ≠ 0}
  obtain ⟨e,he⟩ := read_nonzero w hw j
  let : Nonempty I := ⟨⟨e,he⟩⟩
  obtain ⟨u,hu⟩ := Valuative.maximum P hv r (fun i : I => i.val) (fun i => i.property)
  let c := (evaluate w (coord u.val))⁻¹
  have hv' (f : M →ₗ[K] K) : j (evaluate (c • w) (coord f)) = r f / r u.val := by
    have heq : evaluate (c • w) (coord f) = evaluate w (coord f) * c := by
      funext i
      change f (c i • w i) = f (w i) * c i
      rw [map_smul,smul_eq_mul,mul_comm]
    rw [heq,map_mul,div_eq_mul_inv,show j c = (r u.val)⁻¹ from
      inverse j (u := evaluate w (coord u.val)) u.property]
    rfl
  refine ⟨c,u.val,?_,(hv' _).trans (div_self u.property)⟩
  apply Projective.image_mem (j.comp (evaluate (c • w))) P
  intro f
  rw [AlgHom.comp_apply,hv']
  by_cases hf : r f = 0
  · rw [hf,zero_div]; exact P.zero_mem
  exact hu ⟨f,hf⟩


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
