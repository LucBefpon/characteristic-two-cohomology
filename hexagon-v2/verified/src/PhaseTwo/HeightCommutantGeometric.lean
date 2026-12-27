import PhaseTwo.HeightCommutantLayer
import CharTwo.BarHeightRational

/-! # The height-preserving geometric Cartan commutant is diagonal -/
namespace PhaseTwo.HeightCommutant
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {Z : G.AlgebraAction d.Cartan}

theorem geometric (p : d.SectionData) (hZ : d.Translates Z) (T : d.Cartan →ₗ[K] d.Cartan)
    (hT : ∀ g z, T (Z.act g z) = Z.act g (T z))
    (hJ : ∀ m x, x ∈ d.cartanPiece d.height m → T x ∈ d.cartanPiece d.height m) :
    ∃ c : d.Λ → K, ∀ i z, (T z).val.coeff i = c i • z.val.coeff i := by
  have split (x : d.Cartan) : ∃ (s : Finset F.P) (v : F.P → d.Cartan),
      (∀ b, GroundSection.Eigen d b (v b)) ∧
      (∀ b, GroundSection.Eigen d b (T (v b))) ∧ ∑ b ∈ s, v b = x := by
    obtain ⟨s,v,hv,_,he⟩ := d.split Z.rep x
    have hw (b) (t) (ht : t ∈ d.weights.torus) :
        Z.act t (v b) = d.weights.χ b t • v b := by
      rw [← Z.act_rep]
      exact hv b t ht
    refine ⟨s,v,?_,?_,he⟩
    · intro b t ht i g
      rw [← hZ,hw b t ht,Subalgebra.coe_smul,AddMonoidAlgebra.coeff_smul,
        Finsupp.smul_apply,Pi.smul_apply,smul_eq_mul]
    intro b t ht i g
    rw [← hZ,← hT,hw b t ht,map_smul,Subalgebra.coe_smul,AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply,Pi.smul_apply,smul_eq_mul]
  have each (i : d.Λ) : ∃ c : K, ∀ x, (T x).val.coeff i 1 = c * x.val.coeff i 1 := by
    refine scalar_of_split T (d.sectionValue i 1) (GroundSection.Eigen d) i.val split
      (fun _ _ he => GroundSection.at_one he i) ?_
    intro x he hv
    have hx := weight_layer p i x he hv
    change (T x).val.coeff i 1 = 0
    rw [other_layers d.cartanFamily (fun i => d.height i.val) T hJ i x hx,Pi.zero_apply]
  choose c hc using each
  refine ⟨c,fun i z => funext fun g => ?_⟩
  have he := hc i (Z.act g⁻¹ z)
  rw [hT,hZ,hZ,inv_inv,mul_one] at he
  exact he

end
end PhaseTwo.HeightCommutant
