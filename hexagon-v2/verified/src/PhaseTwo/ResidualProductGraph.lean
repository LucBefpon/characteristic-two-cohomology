import PhaseTwo.ResidualProductConjugate

/-!
# The zero section and the varying conjugation on the localized graph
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

theorem motion_zero (v : Motion G ι) : v.atR (0 : ι → R) = 1 := by
  have h := v.extend_atR 0 (Algebra.ofId K R)
  have he : (Algebra.ofId K R) ∘ (0 : ι → K) = 0 := funext fun _ => map_zero _
  rw [he,show v.atR (0 : ι → K) = 1 from v.zero,map_one] at h
  exact h.symm

namespace CocharacterForm

variable [Infinite K] (c : CocharacterForm F w π ρ) (U : N.Torus F.rank)
    (θ : N.Hom N) (e : Hull.Coord (fixed θ) →ₐ[K] C)
    (v : Motion G ι) (j : N.Hom G) (n : G.Point K)

abbrev graphValue : G.Point (OpenProduct ι (a_w w) (s-a_w w) C) :=
  chartPoint v j n (c.chartValue U θ e ι)
    (OpenProduct.outer K ι _ _ C) (OpenProduct.outer K ι _ _ C)

theorem graph_origin :
    Point.extend (OpenProduct.specialize (AlgHom.id K C) 0 1 1) (c.graphValue U θ e v j n) =
      (j.comp (Hull.incl (fixed θ))).point (⟨e⟩ : (Hull.scheme (fixed θ)).Point C) *
        base C n := by
  rw [graphValue,extend_chart,c.chartValue_at,c.factor_one]
  have he : OpenProduct.specialize (AlgHom.id K C) (0 : ι → C)
      (1 : Fin (a_w w) → Cˣ) (1 : Fin (s-a_w w) → Cˣ) ∘
      OpenProduct.outer K ι (a_w w) (s-a_w w) C = 0 :=
    funext fun i => OpenProduct.specialize_outer _ _ _ _ i
  rw [he,chartPoint,motion_zero,one_mul,inv_one,mul_one]
  rfl

variable {U θ j n}

theorem graph_square (sep : N.separating) (z : TorusPosition F w π U S θ)
    (f : Factors (fixed θ) S θ) (hθ : j.comp θ = (conjugate n).comp j) (hi : n^2 = 1) :
    ∃ g : G.Point (OpenProduct ι (a_w w) (s-a_w w) C),
      Point.extend (OpenProduct.squareB K ι _ _ C) (c.graphValue U θ e v j n) =
        g * ((j.comp (Hull.incl (fixed θ))).point
          (⟨(OpenProduct.base K ι _ _ C).comp e⟩ : (Hull.scheme (fixed θ)).Point _) *
          base _ n) * g⁻¹ := by
  have he : OpenProduct.squareB K ι (a_w w) (s-a_w w) C ∘
      OpenProduct.outer K ι (a_w w) (s-a_w w) C =
      OpenProduct.outer K ι (a_w w) (s-a_w w) C :=
    funext fun i => OpenProduct.squareB_outer _ _ _ _ _ i
  rw [graphValue,extend_chart,he,OpenProduct.squareB,c.chartValue_at,
    c.chart_square sep z f hθ hi]
  exact ⟨_,rfl⟩

end CocharacterForm

end
end PhaseTwo.Residual

