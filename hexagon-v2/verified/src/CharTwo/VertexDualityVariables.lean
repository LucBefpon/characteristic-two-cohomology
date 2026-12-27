import CharTwo.VertexDualityAmbient

/-!
# The variable space of the weighted polynomial presentation

The two families of variables together are a basis of the linear forms,
regardless of their internal weights.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K σ ι S : Type} [Field K] [CommRing S] [Algebra K S]

def vars (K σ ι : Type) [Field K] (i : ι ⊕ σ) : PolyRing K σ ι :=
  flatten K σ ι (X i)

theorem vars_inl (i : ι) : vars K σ ι (.inl i) = X i := sumAlgEquiv_X_inl _ _ _ _

theorem vars_inr (s : σ) : vars K σ ι (.inr s) = C (X s) := sumAlgEquiv_X_inr _ _ _ _

def linearForms (K σ ι : Type) [Field K] := Submodule.span K (Set.range (vars K σ ι))

theorem vars_independent : LinearIndependent K (vars K σ ι) :=
  (MvPolynomial.linearIndependent_X _ K).map' (flatten K σ ι).toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr (flatten K σ ι).injective)

def variableBasis (K σ ι : Type) [Field K] : Module.Basis (ι ⊕ σ) K (linearForms K σ ι) :=
  Module.Basis.span vars_independent

theorem variableBasis_apply (i : ι ⊕ σ) : (variableBasis K σ ι i).val = vars K σ ι i :=
  congrArg Subtype.val (Module.Basis.span_apply vars_independent i)

theorem X_mem (i : ι) : X i ∈ linearForms K σ ι :=
  Submodule.subset_span ⟨_,vars_inl i⟩

theorem CX_mem (s : σ) : C (X s) ∈ linearForms K σ ι :=
  Submodule.subset_span ⟨_,vars_inr s⟩

theorem variable_ext {F H : PolyRing K σ ι →ₐ[K] S}
    (hx : ∀ i, F (X i) = H (X i)) (hc : ∀ s, F (C (X s)) = H (C (X s))) : F = H := by
  have he : F.comp (flatten K σ ι).toAlgHom = H.comp (flatten K σ ι).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change F (vars K σ ι i) = H (vars K σ ι i)
    cases i with
    | inl i => rw [vars_inl,hx]
    | inr s => rw [vars_inr,hc]
  apply AlgHom.ext
  intro p
  obtain ⟨f,rfl⟩ := (flatten K σ ι).surjective p
  exact DFunLike.congr_fun he f

def substitute (K : Type) [Field K] [Algebra K S] (x : ι → S) (y : σ → S) :
    PolyRing K σ ι →ₐ[K] S := (aeval (Sum.elim x y)).comp (flatten K σ ι).symm.toAlgHom

theorem substitute_vars (x : ι → S) (y : σ → S) (i : ι ⊕ σ) :
    substitute K x y (vars K σ ι i) = Sum.elim x y i := by
  change aeval (Sum.elim x y) ((flatten K σ ι).symm (flatten K σ ι (X i))) = _
  rw [AlgEquiv.symm_apply_apply,aeval_X]

theorem substitute_X (x : ι → S) (y : σ → S) (i : ι) : substitute K x y (X i) = x i :=
  (congrArg (substitute K x y) (vars_inl i).symm).trans (substitute_vars x y (.inl i))

theorem substitute_CX (x : ι → S) (y : σ → S) (s : σ) : substitute K x y (C (X s)) = y s :=
  (congrArg (substitute K x y) (vars_inr s).symm).trans (substitute_vars x y (.inr s))

end
end CharTwo.Canonical.Ambient
