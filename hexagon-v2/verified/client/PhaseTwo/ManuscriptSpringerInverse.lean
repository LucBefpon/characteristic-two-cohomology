import PhaseTwo.ManuscriptSpringerRoot

/-!
# Inversion and cancellation of leading terms
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [Infinite K] {x y : G.Point K} {v w : G.lie}

theorem Profile.inv (h : Profile η n x v) (hn : 0 < n) : Profile η n x⁻¹ (-v) := by
  obtain ⟨hx,hf,hv⟩ := h
  have hi := (F.T.rising η).inv_mem hx
  have he : arc hx * arc hi = 1 := by
    apply arc_ext
    intro t
    rw [map_one,map_mul,at_unit,at_unit,map_inv,mul_inv_cancel]
  have hc (b : A) (i : ℕ) (h₀ : 0 < i) (hi' : i ≤ n) :
      ((arc hi).eval b).coeff i = -((arc hx).eval b).coeff i := by
    apply eq_neg_of_add_eq_zero_right
    rw [←arc_coeff hx hi h₀ (fun z j hj hj' => hf z j hj (hj'.trans_le hi')),he,
      Point.one_eval,Polynomial.algebraMap_eq,coeff_C,ite_eq_right h₀.ne']
  refine ⟨hi,fun b i h₀ hi' => ?_,fun b => ?_⟩
  · rw [hc b i h₀ hi'.le,hf b i h₀ hi',neg_zero]
  rw [hc b n hn le_rfl,hv]
  rfl

theorem Profile.earlier (h : Profile η n x v) {m : ℕ} (hm : m < n) (hn : 0 < m) :
    Profile η m x 0 := by
  obtain ⟨hx,hf,_⟩ := h
  exact ⟨hx,fun b i hi hij => hf b i hi (hij.trans hm),fun b => hf b m hn hm⟩

theorem Profile.unique (h : Profile η n x v) (h' : Profile η n x w) : v = w := by
  obtain ⟨_,_,hv⟩ := h
  obtain ⟨_,_,hw⟩ := h'
  exact Subtype.ext (Dual.ext fun z => (hv z).symm.trans (hw z))

theorem OrderAt.shorten (h : OrderAt η n x) {m : ℕ} (hm : m ≤ n) : OrderAt η m x := by
  obtain ⟨hx,hf⟩ := h
  exact ⟨hx,fun b i hi hij => hf b i hi (hij.trans_le hm)⟩

end
end PhaseTwo.ManuscriptSpringer
