import PhaseTwo.ManuscriptVolumeTest
import PhaseTwo.ManuscriptVolumeRelative

/-!
# Relative Frobenius duality on the homogeneous-coordinate model
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier PhaseTwo.DefectGood
open scoped Matrix

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {H : Subgroup (G.Point K)} {C : Submodule K G.lie}
    [Fintype ι] {v : ι → G.lie}

variable {B : Type} [CommRing B] [Algebra K B] [IsDomain B] [IsIntegrallyClosed B]
    [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]

/-- Jacobian criterion over a height-one subring. The determinant need
only have one nonzero value, at the identity. -/
theorem invariant (s : G.Smooth) (u : B →ₐ[K] stationary H C) (hi : Function.Injective u)
    (hd : Degree.degree u.toRingHom hi = 2 ^ Fintype.card ι)
    (hs : ∀ a : stationary H C, ∃ b, u b = a^2)
    (hb : ∀ b, ∃ r : A, (u b).val = r^2)
    (h : ∀ x : ι → stationary H C, jac v x ∈ stationary H C)
    (x : ι → stationary H C) (hx : G.ε (jac v x) ≠ 0) :
    let _ := u.toAlgebra
    ∃ t : stationary H C →ₗ[B] B, Perfect t ∧ Covariant K t x (⟨jac v x,h x⟩ : stationary H C) := by
  let := u.toAlgebra
  let : IsScalarTower K B (stationary H C) := IsScalarTower.of_algebraMap_eq fun c => (u.commutes c).symm
  let := G.coordinate_char
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (stationary H C)) 2 (by decide)
  let J (x : ι → stationary H C) : stationary H C := ⟨_,h x⟩
  have he (x) : (stationary H C).val (J x) = (gradient (coordinates H C v) x).det := rfl
  have ht (j : ι) (b : B) : coordinates H C v j (algebraMap B (stationary H C) b) = 0 := by
    obtain ⟨r,hr⟩ := hb b
    change field G (v j) (u b).val = 0
    rw [hr,sq,field_product,CharTwo.add_self_eq_zero]
  obtain ⟨hJ,hm⟩ := jacobian_of_det (u := (stationary H C).val) Subtype.val_injective he
    (fun j a b => field_product (v j) a.val b.val) ht
  have hn : J x ≠ 0 := by
    intro hz
    have hh : jac v x = 0 := congrArg Subtype.val hz
    exact hx (by rw [hh,map_zero])
  exact relative hJ hi hd hm (covers s (fun a => show (J a).val = jac v a from rfl) x hx) hs hn

end
end PhaseTwo.ManuscriptVolume
