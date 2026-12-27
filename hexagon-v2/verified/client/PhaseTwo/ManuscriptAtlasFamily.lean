import PhaseTwo.ManuscriptAtlasNear
import PhaseTwo.ManuscriptAtlasComponent

/-!
# Uniform control of denominators under inverse translation
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Bar.FiniteGroup
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {T L : Subalgebra K E} {Z P : Ideal T} {I : Ideal L}

variable {f f' : G.Point K → E}
local notation "ev" => AffineGroup.specialize

theorem Family.add (h : Family P f) (h' : Family P f') (hp : P.IsPrime) :
    Family P (fun g => f g + f' g) := by
  obtain ⟨a,b,hb,he⟩ := h
  obtain ⟨c,d,hd,hf⟩ := h'
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact hp.mul_notMem hb hd,fun g => ?_⟩
  simp only [map_mul,map_add,Subalgebra.coe_add,Subalgebra.coe_mul,←he,←hf]
  ring

theorem Family.scale (h : Family P f) (a : A) :
    Family P (fun g => g.eval a • f g) := by
  obtain ⟨c,d,hd,he⟩ := h
  refine ⟨((1 : T) ⊗ₜ[K] a)*c,d,hd,fun g => ?_⟩
  rw [map_mul,Subalgebra.coe_mul,←he,smul_mul_assoc,←smul_one_mul (g.eval a)]
  congr 1
  rw [specialize_apply,Bar.FiniteGroup.slice_simple]
  rfl

theorem Family.unit (h : Family P f) (hs : Stalk P L I)
    (h₁ : f 1 ∉ idealSet I) : Near (fun g => f g ∉ idealSet I) := by
  obtain ⟨a,b,hb,he⟩ := h
  have ha : ev T (1 : G.Point K) a ∉ P := by
    obtain ⟨hu,hu'⟩ := hs.satisfies (a := ev T (1 : G.Point K) a) hb (he 1)
    exact fun hm => h₁ ⟨hu,hu'.mpr hm⟩
  refine ((avoid ha).and (avoid hb)).mono fun g hg h' => ?_
  obtain ⟨_,hu⟩ := hs.satisfies (a := ev T g a) hg.2 (he g)
  exact hg.1 (hu.mp h'.choose_spec)

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

theorem RegularAction.family (hr : RegularAction X T) (hp : P.IsPrime) (x : T) :
    Family P (fun g => translate X E g (x : E)) :=
  hr P hp _ ⟨1,x,Ideal.IsPrime.one_notMem hp,by simp⟩

theorem RegularAction.coefficients (hr : RegularAction X T) (hp : P.IsPrime) (b : T ⊗[K] A) :
    Family P (fun g => translate X E g (ev T g⁻¹ b : E)) := by
  induction b using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add,Subalgebra.coe_add]
    exact ha.add hb hp
  | tmul t a =>
    have h := (hr.family hp t).scale (G.σ a)
    simp only [specialize_apply,Bar.FiniteGroup.slice_simple,Subalgebra.coe_smul,map_smul]
    exact h

end
end PhaseTwo.ManuscriptEmbedding.Atlas
