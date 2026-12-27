import CharTwo.SectionData
import CharTwo.SymbolBiOrderDetection

/-! # Evaluation separates the top torus weight in a homogeneous Cartan layer -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {L A : Type} [Field L] [Infinite L] [CommRing A] [Algebra L A]
  {G : AffineGroup L A} {F : G.Flag} {d : F.Data}

def Eigen (d : F.Data) (a : F.P) (z : d.Cartan) : Prop :=
  ∀ t ∈ d.weights.torus, ∀ (i : d.Λ) (g : G.Point L),
    z.val.coeff i (t⁻¹*g) = d.weights.χ a t * z.val.coeff i g

theorem at_one {a : F.P} {z : d.Cartan} (hz : Eigen d a z)
    (i : d.Λ) (hn : z.val.coeff i 1 ≠ 0) : a = i.val := by
  refine section_at_identity (d := d) (f := ⟨_,z.property i⟩) ?_ hn
  intro t ht
  exact Subtype.ext (funext fun g => hz t ht i g)

theorem top_zero (p : d.SectionData) {a : F.P} {z : d.Cartan} (hz : Eigen d a z)
    (hm : z ∈ d.cartanPiece d.height (d.height a)) (i : d.Λ)
    (h : z.val.coeff i 1 = 0) : z.val.coeff i = 0 := by
  by_cases hi : d.height i.val = d.height a
  · have hf : z.val.coeff i ∈ d.nabla i.val := z.property i
    obtain ⟨x,hx⟩ := hf.1
    change G.regular x = z.val.coeff i at hx
    have he : x ∈ d.weights.eig G.regularL a := by
      intro t ht
      apply p.big.regular_injective
      funext g
      rw [G.regular_left,map_smul,hx,Pi.smul_apply,smul_eq_mul,hz t ht]
    have hm' : x ∈ G.m ^ 1 := by
      rw [pow_one]
      change G.regular x 1 = 0
      rwa [hx]
    have hx' : x = 0 := by
      by_contra hn
      have hu := inducedSpace_eig_order p.big (p.parameters.contracts p.positive)
        (d.mem_inducedSpace.mpr (hx.symm ▸ hf)) he hn hm'
      omega
    rw [← hx,hx',map_zero]
  exact hm i hi

theorem at_one_injective (p : d.SectionData) {i : d.Λ} {z : d.Cartan}
    (hz : Eigen d i.val z) (hm : z ∈ d.cartanPiece d.height (d.height i.val))
    (h : z.val.coeff i 1 = 0) : z = 0 := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  refine top_zero p hz hm j ?_
  by_contra hne
  exact hne ((Subtype.ext (at_one hz j hne) : i = j) ▸ h)

theorem normalized (p : d.SectionData) (i : d.Λ) :
    ∃ z : d.Cartan, z.val.coeff i 1 = 1 := by
  refine ⟨d.cartanFamily.incl i (p.normalized i).f,?_⟩
  change (AddMonoidAlgebra.single i (p.normalized i).f.val).coeff i 1 = 1
  rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same]
  exact (p.normalized i).norm

end
end PhaseTwo.GroundSection
