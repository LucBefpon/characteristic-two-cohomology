import PhaseTwo.ResidualFactorFamily

/-!
# Recovery of all fixed-group coordinates squared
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
    {G : AffineGroup K A} {F : G.Flag}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

namespace FactorUnits

variable [Infinite K] [CharP K 2] {c : CocharacterForm F w π ρ}
    (d : FactorUnits c (fixed θ) S) (sep : N.separating) (z : TorusPosition F w π U S θ)
include d sep z

theorem first_torus :
    RecoversSquares c U θ ⟨fun a _ _ => torusPoint U c.A a⟩ := by
  intro g
  obtain ⟨u,hu⟩ := laurent_square (N := N) d.first ((cochart U c.A).pull g)
  refine ⟨u,?_⟩
  intro R _ _ a b m
  change _ = (((cochart U c.A).hom R a).eval g)^2
  rw [(cochart U c.A).hom_eval,hu _ _ (d.recover sep z a b m).1]

theorem second_torus :
    RecoversSquares c U θ ⟨fun _ b _ => torusPoint U c.B b⟩ := by
  intro g
  obtain ⟨u,hu⟩ := laurent_square (N := N) (d.second^2) ((cochart U c.B).pull g)
  refine ⟨u,?_⟩
  intro R _ _ a b m
  change _ = (((cochart U c.B).hom R b).eval g)^2
  rw [(cochart U c.B).hom_eval]
  exact hu _ _ (by rw [evalUnits_pow,(d.recover sep z a b m).2])

theorem fixed_squares (g : Hull.Coord (fixed θ)) :
    ∃ f : B, ∀ {R : Type} [CommRing R] [Algebra K R]
      (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) (m : (Hull.scheme (fixed θ)).Point R),
        (c.factor U θ a b m).eval f = (m.eval g)^2 := by
  have hA := d.first_torus sep z
  have hB := d.second_torus sep z
  have h := ((hA.inv.mul (RecoversSquares.self c U θ)).mul hB.inv).mul (hA.comp θ)
  obtain ⟨u,rfl⟩ := Hull.onto (fixed θ) g
  obtain ⟨f,hf⟩ := h u
  refine ⟨f,?_⟩
  intro R _ _ a b m
  rw [hf]
  change (( (torusPoint U c.A a)⁻¹ * c.factor U θ a b m * (torusPoint U c.B b)⁻¹ *
    θ.point (torusPoint U c.A a)).eval u)^2 = _
  have he : (torusPoint U c.A a)⁻¹ * c.factor U θ a b m * (torusPoint U c.B b)⁻¹ *
      θ.point (torusPoint U c.A a) = (Hull.incl (fixed θ)).point m := by
    rw [CocharacterForm.factor]
    group
  rw [he]
  rfl

end FactorUnits

end
end PhaseTwo.Residual

