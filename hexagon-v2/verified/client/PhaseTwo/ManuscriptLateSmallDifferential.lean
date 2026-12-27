import PhaseTwo.ManuscriptLateSmallEpsilon

/-! # Corollary 12.4, the preimages use the actual differentials of the vector maps -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open CharTwo.AstraSprint.Lines CharTwo.PhaseTwo.AC
open PhaseTwo.Rep PhaseTwo.DerivedCover
open CharTwo.Extension.Rigidity CharTwo.Vertex
attribute [local instance] tensor_finiteType Sp.finite
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
theorem infinitesimal_char (red : G.Reductive) : CharP (Trunc G.Cone 2) 2 :=
  let := red.domain
  let := Function.Injective.isDomain _ (reference_line red).choose_spec.1
  let := (DualTest.origin K G.Cone).toRingHom.domain_nontrivial
  charP_of_injective_algebraMap (algebraMap K (Trunc G.Cone 2)).injective 2

def Differential (red : G.Reductive) (F : Family G n alt) (T : SO.End n alt G.Cone) : Prop :=
  let := infinitesimal_char red
  F.ρ _ (generic G) = identityPlus T

variable (K)

theorem differential₃ :
    Differential (Sp.reductive K 1) (cover₃ K) (vector₃ K) := by
  let := cone_characteristic (Sp.reductive K 1)
  let := infinitesimal_char (Sp.reductive K 1)
  have hz := (cone_facts K 1).1
  apply tensor_differential (E₃ _) (E₃ _) _ _
      _ _ (fun x => embed₃_map x _) (derivative₃ _ hz)
  intro x
  change three (((cover₃ K).ρ _ (generic (spin₃ K))).mulVec x) = _
  rw [acts₃]
  rw [generic_sp]
  rfl

theorem differential₄ :
    Differential (Blocks.reductive (Sp.reductive K 1) (Sp.reductive K 1)) (cover₄ K) (vector₄ K) := by
  let := cone_characteristic (Blocks.reductive (Sp.reductive K 1) (Sp.reductive K 1))
  let := infinitesimal_char (Blocks.reductive (Sp.reductive K 1) (Sp.reductive K 1))
  have hz := (facts₄ K (fstHom (spin₃ K) (spin₃ K)).pullN).1
  have hw := (facts₄ K (sndHom (spin₃ K) (spin₃ K)).pullN).1
  apply tensor_differential (E₄ _) (E₄ _) _ _
      _ _ (fun x => embed₄_map x _) (derivative₄ _ _ hz hw)
  intro x
  change four (((cover₄ K).ρ _ (generic (spin₄ K))).mulVec x) = _
  rw [acts₄]
  have hl := component (fstHom (spin₃ K) (spin₃ K))
  have hr := component (sndHom (spin₃ K) (spin₃ K))
  change (leftMatrix K _ _).val = _ at hl
  change (rightMatrix K _ _).val = _ at hr
  rw [hl,hr]
  rfl

theorem differential₅ :
    Differential (Sp.reductive K 2) (cover₅ K) (vector₅ K) := by
  let := cone_characteristic (Sp.reductive K 2)
  let := infinitesimal_char (Sp.reductive K 2)
  have hz := (cone_facts K 2).1
  apply tensor_differential (E₅ _) (E₅ _) _ _
      _ _ (fun x => embed₅_map x _) (derivative₅ _ hz)
  intro x
  change five (((cover₅ K).ρ _ (generic (spin₅ K))).mulVec x) = _
  rw [acts₅]
  rw [generic_sp]
  rfl

end
end PhaseTwo.ManuscriptLate.Small
