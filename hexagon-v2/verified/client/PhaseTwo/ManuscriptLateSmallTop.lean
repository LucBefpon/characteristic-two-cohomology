import PhaseTwo.ManuscriptLateSmallPreimage

/-! # Corollary 12.4, the three full-rank preimages -/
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
open CharTwo.AstraSprint.Lines CharTwo.PhaseTwo.AC
open PhaseTwo.Rep PhaseTwo.DerivedCover
open CharTwo.Extension.Rigidity CharTwo.Vertex
attribute [local instance] tensor_finiteType Sp.finite
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

variable (K)
abbrev spin₃ := Sp.group K 1
abbrev spin₄ := prodGroup (spin₃ K) (spin₃ K)
abbrev spin₅ := Sp.group K 2

def vector₃ := operator false 0 (tri (Sp.coneZ K 1))
def left₄ := (Sp.coneZ K 1).map (fstHom (spin₃ K) (spin₃ K)).pullN
def right₄ := (Sp.coneZ K 1).map (sndHom (spin₃ K) (spin₃ K)).pullN
def vector₄ := operator true (p₄ (left₄ K) (right₄ K)) 0
def vector₅ := operator false (p₅ (Sp.coneZ K 2)) (v₅ (Sp.coneZ K 2))

omit [IsAlgClosed K] in
theorem facts₄ (f : (spin₃ K).Cone →ₐ[K] (spin₄ K).Cone) :
    ((Sp.coneZ K 1).map f).transpose = (Sp.coneZ K 1).map f ∧
    (Sp.coneZ K 1).map f * sympJ _ 1 * (Sp.coneZ K 1).map f = 0 := by
  obtain ⟨h,k⟩ := cone_facts K 1
  have hh := congrArg f.toRingHom.mapMatrix k
  rw [map_mul,map_mul,Sp.transport,map_zero] at hh
  exact ⟨by rw [← Matrix.transpose_map,h],hh⟩

theorem preimage₃ :
    Result (Sp.reductive K 1) (preideal (spin₃ K) 1 (vector₃ K)) := by
  have hc := cone_characteristic (Sp.reductive K 1)
  obtain ⟨h,k⟩ := cone_facts K 1
  exact full_result _ (Sp.group_reduced K 1) _ _ ⟨fun _ _ => rfl,fun _ => rfl⟩
    (fun h => by contradiction) (matrix_square _ three three_zero _ _
      (square_zero _ k) (square_zero _ k) (derivative₃ _ h))

theorem preimage₄ :
    Result (Blocks.reductive (Sp.reductive K 1) (Sp.reductive K 1))
      (preideal (spin₄ K) 2 (vector₄ K)) := by
  have hc := cone_characteristic (Blocks.reductive (Sp.reductive K 1) (Sp.reductive K 1))
  have hg := (Product.group_reduced_iff (spin₃ K) (spin₃ K)).mpr
    ⟨Sp.group_reduced K 1,Sp.group_reduced K 1⟩
  obtain ⟨h,k⟩ := facts₄ K (fstHom (spin₃ K) (spin₃ K)).pullN
  obtain ⟨h',k'⟩ := facts₄ K (sndHom (spin₃ K) (spin₃ K)).pullN
  exact full_result _ hg (p₄ (left₄ K) (right₄ K)) 0
    (alternating _ _ _ _ _) (fun _ => rfl)
    (matrix_square _ four four_zero _ _ (square_zero _ k) (square_zero _ k') (derivative₄ _ _ h h'))

theorem preimage₅_top :
    Result (Sp.reductive K 2) (preideal (spin₅ K) 2 (vector₅ K)) := by
  have hc := cone_characteristic (Sp.reductive K 2)
  obtain ⟨h,k⟩ := cone_facts K 2
  exact full_result _ (Sp.group_reduced K 2) (p₅ (Sp.coneZ K 2)) _
    (alternating _ _ _ _ _) (fun h => by contradiction)
    (matrix_square _ five five_zero _ _ (square_zero _ k) (square_zero _ k) (derivative₅ _ h))

end
end PhaseTwo.ManuscriptLate.Small
