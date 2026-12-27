import PhaseTwo.CoverHopfTensor
import PhaseTwo.FieldTest
import PhaseTwo.RepDField

/-! # Rationality of a coaction value by clearing an equivariant denominator -/
namespace PhaseTwo.NormalField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
variable {K L A C W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing C] [Algebra K C] [CommRing W] [Algebra L W]
    {g : C →+* W} (hc : Scalar.Extends K L g)

theorem coaction_extends (A : Type) [CommRing A] [Algebra K A] :
    Scalar.Extends K L (hc.coactionMap A) := by
  let := Algebra.compHom W (algebraMap K L)
  let := IsScalarTower.of_compHom K L W
  let i := hc.point (AlgHom.id L W)
  let j := Algebra.TensorProduct.includeRight (R := K) (A := L) (B := A)
  have e : hc.coactionMap A = (Scalar.tmap L i j).toRingHom := by
    apply RingHom.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | tmul c a =>
      change hc.coactionMap A (c ⊗ₜ[K] a) = Scalar.tmap L i j (c ⊗ₜ[K] a)
      rw [hc.coactionMap_tmul,Scalar.tmap_tmul]
      rfl
  rw [e]
  exact CoverHopf.tensor_extends (i := i) (j := j) hc (Scalar.Extends.original K L A)

include hc in
theorem clear_value (x : W) (a b : C) (he : x * g b = g a)
    (hr : ∀ y : W, y * g b = x * g b → y = x) : ∃ c, g c = x := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have e := congrArg (hc.part u) he
  rw [hc.part_mul,hc.part_apply,hu,one_smul] at e
  exact ⟨hc.part u x,hr _ (by rw [← map_mul,e,he])⟩

theorem regular_action [IsDomain C] (sep : G.separating) (V : G.AlgebraAction C)
    {b : C} (hb : b ≠ 0) {x y : C ⊗[K] A} (e : y * V.ρ b = x * V.ρ b) : y = x := by
  apply sep.specialize_ext
  intro p
  have he := congrArg (specialize C p) e
  rw [map_mul,map_mul] at he
  apply mul_right_cancel₀ (b := specialize C p (V.ρ b)) _ he
  exact fun h => hb (Rep.acts_injectively V p (h.trans (map_zero (V.act p)).symm))

end
end PhaseTwo.NormalField
