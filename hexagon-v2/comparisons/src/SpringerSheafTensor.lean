import SpringerOpenTensor

/-!
# Tensoring line sheaves on the affine spectrum

In this situation the presheaf tensor product already satisfies descent.
A single line sheaf realizes the tensor products over the actual rings
of functions on all opens, compatibly with restriction of pure tensors.
-/
noncomputable section
namespace SpringerAffine.LineSheaf
open PrimeSpectrum TopologicalSpace
open _root_.PhaseTwo.ManuscriptPicard.Grading
open OpenTensor
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 170000

variable {R : Type} [CommRing R] [IsDomain R] {S T P : LineSheaf R}
    {U V : Open R}

def IsTensor (S T P : LineSheaf R) : Prop :=
  ∃ e : ∀ U : Open R, S.Sec U ⊗[Functions U] T.Sec U ≃ₗ[Functions U] P.Sec U,
    ∀ ⦃U V⦄ (h : V ≤ U) (s : S.Sec U) (t : T.Sec U),
      P.res h (e U (s ⊗ₜ[Functions U] t)) = e V (S.res h s ⊗ₜ[Functions V] T.res h t)

section
variable [Algebra (Functions U) (F R)] {q : U}
    (hq : ∀ z : Functions U, algebraMap (Functions U) (F R) z = z.val q)

def sourceEquiv (b : GenericFrame S) :
    S.Sec U ≃ₗ[Functions U] piece hq b.fractional.global.val :=
  let hu := generic_mem q.property
  LinearEquiv.ofBijective
    { toFun := fun s => (⟨b.value hu s,(b.coefficients hu).mpr ⟨s,rfl⟩⟩ : piece hq b.fractional.global.val)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun a s => Subtype.ext (by
        change b.value hu (a • s) = a • b.value hu s
        rw [b.smul,Algebra.smul_def,hq,functions_eq a ⟨_,hu⟩ q]) }
    ⟨fun _ _ e => b.injective hu (congrArg Subtype.val e),fun x => by
      obtain ⟨s,hs⟩ := (b.coefficients hu).mp x.property
      exact ⟨s,Subtype.ext hs⟩⟩

def targetEquiv (I : FractionUnits R) :
    piece hq I.val ≃ₗ[Functions U] (fromIdeal I).sheaf.Sec U where
  toFun x := (fromIdeal I).make (U := U) x.property
  invFun s := ⟨_,(fromIdeal I).value_mem s q⟩
  left_inv _ := rfl
  right_inv s := Subtype.ext (funext fun p => (fromIdeal I).value_eq s q p)
  map_add' _ _ := rfl
  map_smul' a x := by
    refine Subtype.ext (funext fun p => ?_)
    change a • x.val = a.val p * x.val
    rw [Algebra.smul_def,hq,functions_eq a q p]

end

variable (b : GenericFrame S) (d : GenericFrame T)

def tensorModel : Fractional R := fromIdeal (b.fractional.global * d.fractional.global)

theorem on_open (U : Open R) :
    ∃ e : S.Sec U ⊗[Functions U] T.Sec U ≃ₗ[Functions U] (tensorModel b d).sheaf.Sec U,
      ∀ (s : S.Sec U) (t : T.Sec U) (p : U),
        (show (tensorModel b d).sections U from e (s ⊗ₜ[Functions U] t)).val p =
          b.value (generic_mem p.property) s * d.value (generic_mem p.property) t := by
  by_cases hu : generic R ∈ U
  · let q : U := ⟨_,hu⟩
    let := (evaluate q).toAlgebra
    have hq : ∀ z : Functions U, algebraMap (Functions U) (F R) z = z.val q := fun _ => rfl
    let e := TensorProduct.congr (sourceEquiv hq b) (sourceEquiv hq d)
    let u := OpenTensor.tensor hq b.fractional.global d.fractional.global
    exact ⟨(e.trans u).trans (targetEquiv hq _),fun _ _ _ => rfl⟩
  have h₀ : ∀ (M : Type) [AddCommGroup M] [Module (Functions U) M], Subsingleton M := by
    intro M _ _
    have hz (x : M) : x = 0 := by
      rw [←one_smul (Functions U) x,functions_empty hu 1 0,zero_smul]
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  let := h₀ (S.Sec U ⊗[Functions U] T.Sec U)
  let := h₀ ((tensorModel b d).sheaf.Sec U)
  exact ⟨LinearEquiv.ofSubsingleton _ _,fun _ _ p => (hu (generic_mem p.property)).elim⟩

theorem is_tensor : IsTensor S T (tensorModel b d).sheaf := by
  choose e he using on_open b d
  refine ⟨e,?_⟩
  intro U V h s t
  refine Subtype.ext (funext fun p => ?_)
  change (show (tensorModel b d).sections U from e U (s ⊗ₜ[Functions U] t)).val
      ⟨p.val,h p.property⟩ =
    (show (tensorModel b d).sections V from
      e V (S.res h s ⊗ₜ[Functions V] T.res h t)).val p
  rw [he,he,b.natural,d.natural]

theorem exists_tensor (S T : LineSheaf R) : ∃ P : LineSheaf R, IsTensor S T P :=
  ⟨_,is_tensor S.genericFrame T.genericFrame⟩

#print axioms sourceEquiv
#print axioms targetEquiv
#print axioms on_open
#print axioms is_tensor
#print axioms exists_tensor
end SpringerAffine.LineSheaf
