import PhaseTwo.ManuscriptEarlyLocalPairs
import PhaseTwo.ChartPoly

/-! # Coordinates on the zero scheme of the stabilized differential -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Stabilization
open CharTwo.Local.Pairs MvPolynomial
variable {I J : Type} [CharP K 2] (D : Differential K (Q J K))

local notation "R" => Q (Slots I J) K
local notation "E" => Polynomial.extension I D
local notation "T" => total I D

open PhaseTwo.Chart

variable (π : Q J K →ₐ[K] A)

def axis (I : Type) (π : Q J K →ₐ[K] A) : Q (Slots I J) K →ₐ[K] MvPolynomial I A :=
  (mapAlgHom π).comp restrict

omit [CharP K 2] in
theorem axis_u (i : I) : axis I π (X (u i)) = X i := by
  rw [axis,AlgHom.comp_apply,restrict_u,mapAlgHom_apply,map_X]

omit [CharP K 2] in
theorem axis_z (a : Q J K) : axis I π (rename z a) = C (π a) := by
  rw [axis,AlgHom.comp_apply,restrict_rename,mapAlgHom_apply,map_C]; rfl

omit [CharP K 2] in
theorem axis_v (i : I) : axis I π (X (v i)) = 0 := by
  rw [axis,AlgHom.comp_apply,restrict_v,map_zero]

theorem axis_d (h : ∀ a, π (D.d a) = 0) (f : R) : axis I π ((T).d f) = 0 := by
  apply MvPolynomial.ext
  intro a
  rw [axis,AlgHom.comp_apply,← restrict_chain,mapAlgHom_apply,coeff_map,
    Polynomial.extension_coeff]
  exact h _

variable (ρ : Q (Slots I J) K →ₐ[K] B) (hπ : Function.Surjective π) (hρ : Function.Surjective ρ)
   (r : B →ₐ[K] MvPolynomial I A) (l : A →ₐ[K] B)
   (hr : ∀ f, r (ρ f) = axis I π f)
   (hl : ∀ a, l (π a) = ρ (rename z a))
   (hv : ∀ i, ρ (X (v i)) = 0)

omit [CharP K 2] in
include hπ hr hl in
theorem axis_right : Function.RightInverse (poly l (fun i => ρ (X (u i)))) r := by
  have h : r.comp (poly l (fun i => ρ (X (u i)))) = AlgHom.id K _ := by
    apply poly_ext
    · intro a
      obtain ⟨x,rfl⟩ := hπ a
      rw [AlgHom.comp_apply,poly_C,hl,hr,axis_z,AlgHom.id_apply]
    intro i
    rw [AlgHom.comp_apply,poly_X,hr,axis_u,AlgHom.id_apply]
  exact DFunLike.congr_fun h

omit [CharP K 2] in
include hρ hr hl hv in
theorem axis_left : Function.LeftInverse (poly l (fun i => ρ (X (u i)))) r := by
  have h : (poly l (fun i => ρ (X (u i)))).comp (axis I π) = ρ := by
    apply MvPolynomial.algHom_ext
    intro s
    rw [AlgHom.comp_apply]
    rcases s with i|j|i
    · rw [axis_u,poly_X]
    · change poly _ _ (axis I π (X (z j))) = ρ (X (z j))
      rw [← rename_X z,axis_z,poly_C,hl]
    · rw [axis_v,map_zero,hv]
  intro b
  obtain ⟨f,rfl⟩ := hρ b
  rw [hr]
  exact DFunLike.congr_fun h f

omit [CharP K 2] in
include hπ hρ hr hl hv in
theorem axis_bijective : Function.Bijective r :=
  ⟨(axis_left π ρ hρ r l hr hl hv).injective,(axis_right π ρ hπ r l hr hl).surjective⟩

end Stabilization

end
end PhaseTwo.Manuscript.Local
