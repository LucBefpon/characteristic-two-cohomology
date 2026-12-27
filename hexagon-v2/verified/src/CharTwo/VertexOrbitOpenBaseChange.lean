import CharTwo.VertexOrbitOpenFlatCover

/-!
# Faithful flatness after arbitrary base change to the open orbit

The base change by a test point p is faithfully flat when that point
lands in the union of the free charts. No reducedness, finite type or
field condition is imposed on the test algebra.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open Module
open scoped TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
open TensorProduct.AlgebraTensorModule

theorem faithfullyFlat_algebraMap [h : Algebra R S] :
    FaithfullyFlat (algebraMap R S) ↔ Faithful R S := by
  have he : (algebraMap R S).toAlgebra = h := Algebra.algebra_ext _ _ (fun _ => rfl)
  change @Faithful R S _ _ (algebraMap R S).toAlgebra ↔ _
  rw [he]

section
variable (R S T) [Algebra R S] [Algebra R T]
    (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module S M] [Module S N] [IsScalarTower R S M] [IsScalarTower R S N]

def change : (S ⊗[R] T) ⊗[S] M ≃+ T ⊗[R] M :=
  (TensorProduct.comm S _ _).toAddEquiv.trans
    ((cancelBaseChange R S S M T).toAddEquiv.trans (TensorProduct.comm R _ _).toAddEquiv)

theorem change_apply (s : S) (t : T) (m : M) :
    change R S T M ((s ⊗ₜ[R] t) ⊗ₜ[S] m) = t ⊗ₜ[R] (s • m) := by
  change TensorProduct.comm R M T (cancelBaseChange R S S M T
    (TensorProduct.comm S _ _ ((s ⊗ₜ[R] t) ⊗ₜ[S] m))) = _
  rw [TensorProduct.comm_tmul,cancelBaseChange_tmul,TensorProduct.comm_tmul]

theorem change_one (m : M) :
    change R S T M ((1 : S ⊗[R] T) ⊗ₜ[S] m) = (1 : T) ⊗ₜ[R] m := by
  rw [Algebra.TensorProduct.one_def,change_apply,one_smul]

theorem change_natural (f : M →ₗ[S] N) (x : (S ⊗[R] T) ⊗[S] M) :
    change R S T N (f.lTensor _ x) =
      (f.restrictScalars R).lTensor T (change R S T M x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul a m =>
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => rw [TensorProduct.add_tmul,map_add,map_add,ha,hb,map_add,map_add]
    | tmul s t => rw [LinearMap.lTensor_tmul,change_apply,change_apply,
        LinearMap.lTensor_tmul,LinearMap.restrictScalars_apply,map_smul]

theorem Flat.baseChange (h : Flat R T) : Flat S (S ⊗[R] T) := by
  intro U V _ _ _ _ f hf x y he
  let := Module.restrictScalars R S U
  let := Module.restrictScalars R S V
  let := IsScalarTower.restrictScalars R S U
  let := IsScalarTower.restrictScalars R S V
  apply (change R S T U).injective
  apply h (f.restrictScalars R) hf
  rw [←change_natural,←change_natural,he]

end

section
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Algebra K S] [IsDomain A] {i : B →ₐ[K] A} {p : B →ₐ[K] S}

theorem pure_change (hi : Function.Injective i) (hp : Covers p (charts i)) :
    letI := i.toAlgebra
    letI := p.toAlgebra
    Pure S (S ⊗[B] A) := by
  let := i.toAlgebra
  let := p.toAlgebra
  intro M _ _
  let := Module.restrictScalars B S M
  let := IsScalarTower.restrictScalars B S M
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he := congrArg (change B S A M) hx
  rw [TensorProduct.mk_apply,change_one,map_zero] at he
  apply hp.vanish x
  intro s hs
  obtain ⟨n,hn⟩ := chart_pure hs.2 ((map_ne_zero_iff i hi).mpr hs.1) x he
  refine ⟨n,?_⟩
  rw [←map_pow]
  exact hn

theorem faithful_change (hi : Function.Injective i) (h : Covers i (charts i))
    (hp : Covers p (charts i)) :
    letI := i.toAlgebra
    letI := p.toAlgebra
    Faithful S (S ⊗[B] A) := by
  let := i.toAlgebra
  let := p.toAlgebra
  exact ⟨Flat.baseChange B S A (flat_of_cover h),pure_change hi hp⟩

theorem fppf_change [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (hi : Function.Injective i) (h : Covers i (charts i)) (hp : Covers p (charts i)) :
    letI := i.toAlgebra
    letI := p.toAlgebra
    Fppf (algebraMap S (S ⊗[B] A)) := by
  let := i.toAlgebra
  let := p.toAlgebra
  let := Algebra.FiniteType.isNoetherianRing K B
  let : Algebra.FiniteType B A := finiteType i
  let : Algebra.FinitePresentation B A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨faithfullyFlat_algebraMap.mpr (faithful_change hi h hp),
    RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.baseChange S)⟩

end
end
end CharTwo.OrbitOpen
