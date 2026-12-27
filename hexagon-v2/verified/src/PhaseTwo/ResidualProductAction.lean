import PhaseTwo.OrbitMaps
import PhaseTwo.MultiplicityOrigins
import CharTwo.BarFrobeniusAction

/-!
# Conjugation by arbitrary chart parameters on first invariants

Each matrix coefficient of the action on first invariants is a square.
This allows the translating group element to vary over the full test
ring while its action at the slice still descends.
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

open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Orbit
open scoped TensorProduct
open Algebra.TensorProduct

variable {D : Type} [CommRing D] [Algebra K D]
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem first_range (X : G.AlgebraAction B) (s : G.Smooth)
    (i : D →ₐ[K] R) (hs : Local.Squares i.toRingHom)
    (p : B →ₐ[K] R) (hp : ∀ v : X.firstInvariants, p v.val ∈ i.range)
    (g : G.Point R) (v : X.firstInvariants) :
    X.point p g v.val ∈ i.range := by
  have he := first_factors X s v
  obtain ⟨t,ht⟩ := liftRight_mem (squares K A).val Subtype.val_injective
    ((firstAction X s).ρ v) (fun u => ⟨⟨_,he u⟩,rfl⟩)
  change liftRight X.firstInvariants (squares K A).val t = _ at ht
  change ((X.point p g).comp X.firstInvariants.val) v ∈ i.range
  rw [first_equivariant X s p g,AlgebraAction.point_def,← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | add u w hu hw => rw [map_add,map_add]; exact i.range.add_mem hu hw
  | tmul b a =>
    rw [liftRight,Algebra.TensorProduct.map_tmul,productMap_apply_tmul]
    apply i.range.mul_mem (hp b)
    obtain ⟨x,hx⟩ := (mem_squares_iff (K := K) _).mp a.property
    change g.eval a.val ∈ i.range
    rw [← hx,map_pow]
    exact hs _

end
end PhaseTwo.Residual

