import PhaseTwo.NormalFieldFull

/-! # The generic regularity test for the literal normalizations over every field -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {X' : (G.extendField L).AlgebraAction U}

theorem criterion_descend [IsDomain B] [IsDomain U] [Algebra.IsIntegral K L]
    (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x)) (h : Criterion X')
    {Z : G.AlgebraAction (Norm B)} (hz : Lift X Z) : Criterion X := by
  have ht := comparison hb hx h
  intro a b hb'
  constructor
  · intro hr
    obtain ⟨z,he⟩ := (h (f a) (f b) ((map_ne_zero_iff _ hb.injective).mpr hb')).mp
      (regular_extend hb hx hr)
    obtain ⟨x,rfl⟩ := reflected hb hb' he
    refine ⟨x,ht.injective ?_⟩
    rw [map_mul,normMap_apply,normMap_apply,he]
  rintro ⟨z,he⟩
  have h₁ := hz.model
  exact regular_of_fraction (Y := Z)
    ⟨h₁.target,h₁.injective,h₁.equivariant,h₁.birational,h₁.integral⟩ he

theorem intrinsic [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive) :
    Criterion (G.coneAction red.smooth) ∧ Criterion (G.involutionAction red.smooth) := by
  let M := AlgebraicClosure K
  let r := red.extendField M
  obtain ⟨_,_⟩ := SquarePair.domains red
  obtain ⟨_,_⟩ := SquarePair.domains r
  obtain ⟨⟨_,h⟩,⟨_,h'⟩⟩ := lifts red
  exact ⟨criterion_descend (cone_scalar red M) (cone_coaction red M) (criteria r).1 h,
    criterion_descend (inv_scalar red M) (inv_coaction red M) (criteria r).2 h'⟩

end PhaseTwo.NormalField
