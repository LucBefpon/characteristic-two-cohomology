import PhaseTwo.ResidualProductTranslate
import PhaseTwo.ResidualProductGraph

/-!
# Passage from translated slices to the localized invariant product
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

open _root_.PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge
open MvPolynomial
variable {C D ι : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {p q : ℕ}

open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Orbit
open scoped TensorProduct
open Algebra.TensorProduct

namespace OpenProduct

theorem composite_base (ι : Type) (p q : ℕ) (e : D →ₐ[K] C) (u : D) :
    base K ι p q C (e u) ∈ ((squareB K ι p q C).comp (invariantMap ι p q e)).range := by
  refine ⟨base K ι p q D u,?_⟩
  change (((squareB K ι p q C).comp (invariantMap ι p q e)).comp (base K ι p q D)) u = _
  rw [AlgHom.comp_assoc,invariantMap_base,← AlgHom.comp_assoc,squareB_base]
  rfl

theorem descend [CharP K 2] [IsDomain C] {e : D →ₐ[K] C}
    {y : OpenProduct ι p q C}
    (h : squareB K ι p q C y ∈ ((squareB K ι p q C).comp (invariantMap ι p q e)).range) :
    y ∈ (invariantMap ι p q e).range := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,squareB_inj K ι p q C hu⟩

def atUnit (K ι : Type) [Field K] (p q : ℕ) (C : Type) [CommRing C] [Algebra K C] :
    OpenProduct ι p q C →ₐ[K] C :=
  specialize (AlgHom.id K C) 0 1 1

end OpenProduct

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {M : AffineGroup K B} {red : G.Reductive} {redM : M.Reductive}
    {x : Null G} {z : Null M}

theorem translated_product {e : M.Hom G} (n : G.Point K)
    (hc : ∀ {R : Type} [CommRing R] [Algebra K R] (m : M.Point R),
      base R n * e.point m = e.point m * base R n)
    (φ : GroupCoord red x →ₐ[K] OpenProduct ι p q (GroupCoord redM z))
    (hi : ((OpenProduct.atUnit K ι p q _).comp φ).comp (groupProjection red x) =
      (e.point (⟨groupProjection redM z⟩ : M.Point (GroupCoord redM z)) *
        base (GroupCoord redM z) n).eval)
    (hg : ∃ g : G.Point (OpenProduct ι p q (GroupCoord redM z)),
      ((OpenProduct.squareB K ι p q _).comp φ).comp (groupProjection red x) =
      (g * (e.point (⟨(OpenProduct.base K ι p q _).comp (groupProjection redM z)⟩ :
        M.Point (OpenProduct ι p q _)) * base _ n) * g⁻¹).eval)
    (v : groupRing red x) :
    φ v.val ∈ (OpenProduct.invariantMap ι p q (groupRing redM z).val).range := by
  let := group_domain redM z
  apply OpenProduct.descend
  exact translated_slice n hc hi (OpenProduct.base K ι p q _) _
    (OpenProduct.composite_squares ι p q (groupRing_squares redM z))
    (OpenProduct.composite_base ι p q (groupRing redM z).val)
    ((OpenProduct.squareB K ι p q _).comp φ) hg v

end
end PhaseTwo.Residual

