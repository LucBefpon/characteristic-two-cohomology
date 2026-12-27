import CharTwo.DerivedCharacter

/-!
# Integral characters of finite-dimensional spaces of weights

A finite-dimensional subspace of any rational module meets just finitely
many weight spaces nontrivially. We use this even when the ambient module
is infinite dimensional. All multiplicities are integers in the group ring
of the actual character lattice.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag}
    (d : F.Data)


variable [Infinite K] (V : G.Representation M) (U : Submodule K M)

theorem weight_support (fin : Module.Finite K U) :
    {a : F.P | U ⊓ d.schemeWeight V a ≠ ⊥}.Finite := by
  classical
  let b := Module.finBasis K U
  let p := d.split V
  let s := Finset.univ.biUnion (fun i => p.support (b i).val)
  apply s.finite_toSet.subset
  intro a ha
  by_contra h
  have hz (i : Fin (Module.finrank K U)) : p.proj a (b i).val = 0 := by
    apply p.zero_outside
    exact fun hi => h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have hv : (p.proj a).comp U.subtype = 0 := b.ext hz
  apply ha
  rw [d.schemeWeight_eq]
  apply eq_bot_iff.mpr
  intro x hx
  have hxx : p.proj a x = x := p.proj_same hx.2
  exact hxx.symm.trans (LinearMap.congr_fun hv (⟨x,hx.1⟩ : U))

theorem multiplicity_support (fin : Module.Finite K U) :
    (Function.support fun a : F.P =>
      (Module.finrank K (U ⊓ d.schemeWeight V a : Submodule K M) : ℤ)).Finite := by
  apply (d.weight_support V U fin).subset
  intro a h
  change U ⊓ d.schemeWeight V a ≠ ⊥
  intro hz
  apply h
  dsimp only
  rw [hz,Module.finrank_zero_of_subsingleton, Nat.cast_zero]

def integralChar (fin : Module.Finite K U) : AddMonoidAlgebra ℤ F.P :=
  .ofCoeff (Finsupp.ofSupportFinite _ (d.multiplicity_support V U fin))

theorem integralChar_coeff (fin : Module.Finite K U) (a : F.P) :
    (d.integralChar V U fin).coeff a = Module.finrank K (U ⊓ d.schemeWeight V a : Submodule K M) :=
  rfl

def integralCharOf (fin : Module.Finite K M) : AddMonoidAlgebra ℤ F.P :=
  d.integralChar V ⊤ inferInstance

theorem integralCharOf_coeff (fin : Module.Finite K M) (a : F.P) :
    (d.integralCharOf V fin).coeff a = Module.finrank K (d.schemeWeight V a) := by
  rw [integralCharOf,d.integralChar_coeff,top_inf_eq]

end
end CharTwo.AffineGroup.Flag.Data

