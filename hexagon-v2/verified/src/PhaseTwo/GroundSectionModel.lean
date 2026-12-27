import PhaseTwo.GroundSectionTop
import PhaseTwo.UpperFieldWeight
import PhaseTwo.MonoidForm

/-! # Data for descent of a Cartan presentation with a split torus

Sections on the comparison group appear squared when pulled back through
relative Frobenius. Their values in this convention are L-linear.
-/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {L S : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing S] [Algebra L S] {F : (G.extendField L).Flag} {d : F.Data}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}

structure Model (d : F.Data) (X : G.frobeniusTwist.AlgebraAction R)
    (Y : (G.extendField L).AlgebraAction S) (e : R →+* S) where
  data : d.SectionData
  geo : UpperField.Geometric X Y e
  E : S ≃+* d.Cartan
  scalar : ∀ (c : L) (z : S), E (c^2 • z) = c • E z
  translate : ∀ (g : (G.extendField L).Point L) z i y,
    (E (Y.act g z)).val.coeff i y = (E z).val.coeff i (g⁻¹*y)
  layer : ∀ (x : R) (m : ℤ), ∃ y : R, E (e y) ∈ d.cartanPiece d.height m ∧
    ∀ i : d.Λ, d.height i.val = m → (E (e y)).val.coeff i = (E (e x)).val.coeff i

variable (p : Model d X Y e)

def value (i : d.Λ) (g : (G.extendField L).Point L) : S →ₗ[L] L where
  toFun z := (p.E z).val.coeff i g ^ 2
  map_add' x y := by
    rw [map_add,Subalgebra.coe_add,AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,Pi.add_apply,AffineGroup.add_sq L]
  map_smul' c x := by
    obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq (c : L) (by decide : 0 < 2)
    rw [p.scalar,Subalgebra.coe_smul,AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply,Pi.smul_apply,smul_eq_mul,mul_pow]
    rfl

theorem value_apply (i : d.Λ) (g : (G.extendField L).Point L) (z : S) :
    value p i g z = (p.E z).val.coeff i g ^ 2 := rfl

theorem value_point (i : d.Λ) (g : (G.extendField L).Point L) (z : S) :
    value p i 1 (Y.act g⁻¹ z) = value p i g z := by
  rw [value_apply,value_apply,p.translate,inv_inv,mul_one]

theorem value_ne (i : d.Λ) : ∃ x : R, value p i 1 (e x) ≠ 0 := by
  obtain ⟨z,hz⟩ := normalized p.data i
  obtain ⟨w,rfl⟩ := p.E.surjective z
  have hn : value p i 1 w = 1 := by rw [value_apply,hz,one_pow]
  by_contra! hc
  obtain ⟨s,he⟩ := p.geo.scalar.expand w
  rw [← he,map_sum] at hn
  simp only [map_smul,hc,smul_zero,Finset.sum_const_zero,zero_ne_one] at hn

end
end PhaseTwo.GroundSection
