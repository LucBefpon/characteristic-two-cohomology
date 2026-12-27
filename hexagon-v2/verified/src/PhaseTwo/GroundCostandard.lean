import PhaseTwo.GroundPoint

/-! # Regularly induced modules on the relative twist

The right transformation laws are imposed after the fixed field extension,
on pullback by relative Frobenius. The functions belong to K[G^(1)].
-/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L]

variable [Infinite L] {F : (G.extendField L).Flag} {d : F.Data}

def induced (d : F.Data) (a : F.P) : Submodule K (Relative.Twist K A) where
  carrier := {f | (∀ g, ∀ u ∈ d.weights.lower, evaluate G L f (g*u⁻¹) = evaluate G L f g) ∧
    ∀ g, ∀ t ∈ d.weights.torus,
      evaluate G L f (g*t⁻¹) = d.weights.χ a t ^ 2 * evaluate G L f g}
  zero_mem' := by
    rw [Set.mem_ofPred_eq,map_zero]
    exact ⟨fun _ _ _ => rfl,fun _ _ _ => (mul_zero _).symm⟩
  add_mem' {x y} hx hy := by
    refine ⟨fun g u hu => ?_,fun g t ht => ?_⟩
    · rw [map_add,Pi.add_apply,Pi.add_apply,hx.1 _ _ hu,hy.1 _ _ hu]
    rw [map_add,Pi.add_apply,Pi.add_apply,hx.2 _ _ ht,hy.2 _ _ ht,mul_add]
  smul_mem' c x hx := by
    refine ⟨fun g u hu => ?_,fun g t ht => ?_⟩
    · rw [map_smul,Pi.smul_apply,Pi.smul_apply,hx.1 _ _ hu]
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,hx.2 _ _ ht,mul_smul_comm]

variable [CharP L 2] [IsAlgClosed L]

theorem induced_iff (a : F.P) (f : Relative.Twist K A) :
    f ∈ induced d a ↔ ∃ z ∈ d.nabla a, ∀ g, evaluate G L f g = z g ^ 2 := by
  constructor
  · intro hf
    obtain ⟨x,hx⟩ := points_square (G := G) ((1:L) ⊗ₜ[K] f)
    simp only [points_one] at hx
    refine ⟨(G.extendField L).regular x,⟨⟨x,rfl⟩,?_,?_⟩,hx⟩
    · intro g u hu
      apply frobenius_inj L 2
      exact (hx _).symm.trans ((hf.1 _ _ hu).trans (hx _))
    intro g t ht
    apply frobenius_inj L 2
    exact (hx _).symm.trans (by rw [hf.2 _ _ ht,hx,map_mul]; rfl)
  rintro ⟨z,hz,h⟩
  refine ⟨fun g u hu => ?_,fun g t ht => ?_⟩
  · rw [h,h,hz.2.1 _ _ hu]
  rw [h,h,hz.2.2 _ _ ht,mul_pow]

def family (d : F.Data) : IndexedAlgebra K (Relative.Twist K A) d.Λ where
  space i := induced d i.val
  one := by
    apply (induced_iff (d := d) _ _).mpr
    exact ⟨1,d.nabla_one,fun g => by rw [map_one,Pi.one_apply,one_pow]⟩
  mul := by
    intro i j f g hf hg
    obtain ⟨x,hx,hex⟩ := (induced_iff (d := d) _ _).mp hf
    obtain ⟨y,hy,hey⟩ := (induced_iff (d := d) _ _).mp hg
    refine (induced_iff (d := d) _ _).mpr ⟨x*y,d.nabla_mul hx hy,fun t => ?_⟩
    rw [map_mul,Pi.mul_apply,hex,hey,Pi.mul_apply,mul_pow]

abbrev Cartan (d : F.Data) := ↥(family d).sums

end
end PhaseTwo.GroundSection
