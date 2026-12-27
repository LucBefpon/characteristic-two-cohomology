import PhaseTwo.OrbitFieldChainCoefficients

/-! # A sharp criterion for the invariant chain with ground relative squares -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable {L : Type} [Field L] [Algebra K L]
open Scalar
variable [IsAlgClosed L] [Algebra.FiniteType K A] [CharP K 2] [CharP L 2]
    {C : Type} [CommRing C] [Algebra L C] {j : B →+* C} (w : Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hw : FieldTest.Compatible w X Y)
    {p : B →ₐ[K] K} {q : C →ₐ[L] L} (hp : ∀ b, q (j b) = algebraMap K L (p b))
include hw hp


theorem radical_base (s : G.Smooth) (ho : Observed (Y.stabilizer q)) (hf : Full Y q)
    (he : invariant X p ≤ relative (redRight X p)) :
    (X.schemeStabilizer p).ideal.radical.map (incl K L A) =
      (Y.schemeStabilizer q).ideal.radical := by
  apply le_antisymm
  · rw [← KernelField.stabilizer_ideal w hw hp]
    apply Ideal.map_le_iff_le_comap.mpr
    rintro a ⟨n,hn⟩
    exact ⟨n,by rw [← map_pow]; exact Ideal.mem_map_of_mem _ hn⟩
  rw [Y.stabilizer_radical q]
  exact ho.trans ((cut_mono (geometric_right w hw hp s hf he)).trans (cut_right _))

theorem reduction_reduced (s : G.Smooth) (ho : Observed (Y.stabilizer q)) (hf : Full Y q)
    (he : invariant X p ≤ relative (redRight X p)) :
    IsReduced (L ⊗[K] (A ⧸ (X.schemeStabilizer p).ideal.radical)) := by
  let e := ((Extends.original K L A).quotient_map (X.schemeStabilizer p).ideal.radical).equiv
  let : IsReduced ((L ⊗[K] A) ⧸ (X.schemeStabilizer p).ideal.radical.map (incl K L A)) := by
    rw [radical_base w hw hp s ho hf he]
    exact reduced_quotient _
  exact isReduced_of_injective e e.injective

end
end PhaseTwo.OrbitFieldChain
