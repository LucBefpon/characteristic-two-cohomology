import SpringerSheafTensor

/-!
# Comparison of the tensor laws

Global functions are the base ring, so the tensor comparison on the
whole spectrum gives the tensor product over R. We use the release's
actual Picard group as target and compare sheaves up to O-linear
isomorphism.
-/
noncomputable section
namespace SpringerAffine.LineSheaf
open PrimeSpectrum TopologicalSpace
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Grading
open _root_.PhaseTwo.ManuscriptPicard.Lines
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 160000

variable {R : Type} [CommRing R] [IsDomain R] {S T P : LineSheaf R}

theorem global_ring (R : Type) [CommRing R] [IsDomain R] :
    Function.Bijective (algebraMap R (Functions (⊤ : Open R))) := by
  constructor
  · intro a b e
    exact IsFractionRing.injective R (F R) (congrArg
      (fun z : Functions (⊤ : Open R) => z.val ⟨generic R,trivial⟩) e)
  intro z
  obtain ⟨x,hx,e⟩ := z.property
  change x ∈ On 1 ⊤ at hx
  rw [on_top,Submodule.mem_one] at hx
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a,Subtype.ext e.symm⟩

theorem compatible (S T : LineSheaf R) :
    TensorProduct.CompatibleSMul R (Functions (⊤ : Open R)) (Γ S) (Γ T) := by
  constructor
  intro a s t
  obtain ⟨r,rfl⟩ := (global_ring R).surjective a
  rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,TensorProduct.smul_tmul]

theorem IsTensor.global (h : IsTensor S T P) :
    Nonempty (Γ S ⊗[R] Γ T ≃ₗ[R] Γ P) := by
  let A := Functions (⊤ : Open R)
  let : TensorProduct.CompatibleSMul R A (Γ S) (Γ T) := compatible S T
  let : SMulCommClass A R (Γ S) := by
    constructor
    intro a r x
    obtain ⟨u,rfl⟩ := (global_ring R).surjective a
    rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,smul_comm]
  obtain ⟨e,_⟩ := h
  exact ⟨(TensorProduct.equivOfCompatibleSMul A R R (Γ S) (Γ T)).trans
    ((e ⊤).restrictScalars R)⟩

theorem IsTensor.cls (h : IsTensor S T P) : P.cls = S.cls * T.cls := by
  unfold LineSheaf.cls
  rw [←Lines.mk_tensor,Lines.eq_iff]
  exact h.global.map LinearEquiv.symm

theorem tensor_iff : P.cls = S.cls * T.cls ↔
    ∃ Q : LineSheaf R, IsTensor S T Q ∧ Nonempty (Isomorphism P Q) := by
  constructor
  · intro h
    obtain ⟨Q,hq⟩ := exists_tensor S T
    exact ⟨Q,hq,cls_iff.mp (h.trans hq.cls.symm)⟩
  rintro ⟨Q,hq,e⟩
  exact (cls_iff.mpr e).trans hq.cls

theorem unit : (fromIdeal (1 : FractionUnits R)).sheaf.cls = 1 := by
  let L := fromIdeal (1 : FractionUnits R)
  let e : Γ L.sheaf ≃ₗ[R] R := ((L.evalEquiv (U := ⊤) trivial).trans
    (LinearEquiv.ofEq _ _ (on_top 1))).trans Lines.one.symm
  rw [← Lines.mk_one R]
  exact (Lines.eq_iff _ _).mpr ⟨e⟩

#print axioms global_ring
#print axioms IsTensor.global
#print axioms IsTensor.cls
#print axioms tensor_iff
#print axioms unit
end SpringerAffine.LineSheaf
