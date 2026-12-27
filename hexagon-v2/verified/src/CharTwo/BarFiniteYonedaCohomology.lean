import CharTwo.BarFiniteYonedaHom

/-!
# Kernel modulo image for finite rational intertwiners

These groups use the individual terms of the input resolution. In
degree zero there is no incoming differential. In positive degrees
the denominator is the image of postcomposition with the preceding
differential. Each quotient is finite dimensional.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

variable [Module.Finite K A]
attribute [local instance] FiniteGroup.dualFinite
local notation "ε" => Dual.augmentation G

namespace FiniteResolution
variable (J : FiniteResolution G)


abbrev cocycles (q : ℕ) := LinearMap.ker (J.δ q)

def incoming (q : ℕ) : J.cochains q →ₗ[K] J.cocycles (q+1) :=
  (J.δ q).codRestrict _ fun f => LinearMap.mem_ker.mpr (J.δ_sq f)

def boundaries : (q : ℕ) → Submodule K (J.cocycles q)
  | 0 => ⊥
  | q+1 => LinearMap.range (J.incoming q)

abbrev Cohomology (q : ℕ) :=
  @HasQuotient.Quotient _ _ (Submodule.hasQuotient (R := K) (M := J.cocycles q)) (J.boundaries q)

def cls (q : ℕ) := Submodule.mkQ (R := K) (M := J.cocycles q) (J.boundaries q)

theorem cls_surjective (q : ℕ) : Function.Surjective (J.cls q) := by
  intro x
  obtain ⟨z,rfl⟩ := Quotient.exists_rep x
  exact ⟨z,rfl⟩

theorem cohomology_finite (q : ℕ) : Module.Finite K (J.Cohomology q) := by
  let _ := J.cochains_finite q
  exact Module.Finite.of_surjective (J.cls q) (J.cls_surjective q)

theorem closed (z : J.cocycles q) (c : Ground ε) : J.d q (z.val.val c) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp z.property)) c

theorem cocycles_image (q : ℕ) :
    (J.cocycles q).map (J.cochainEquiv q).toLinearMap = J.model.TermCycles q := by
  apply le_antisymm
  · rintro _ ⟨f,hf,rfl⟩
    exact LinearMap.mem_ker.mpr ((J.cochainEquiv_δ f).symm.trans
      ((congrArg (J.cochainEquiv (q+1)) (LinearMap.mem_ker.mp hf)).trans (map_zero _)))
  intro g hg
  obtain ⟨f,rfl⟩ := (J.cochainEquiv q).surjective g
  refine ⟨f,LinearMap.mem_ker.mpr ((J.cochainEquiv (q+1)).injective ?_),rfl⟩
  rw [J.cochainEquiv_δ,LinearMap.mem_ker.mp hg,map_zero]

def cyclesEquiv (q : ℕ) : J.cocycles q ≃ₗ[K] J.model.TermCycles q :=
  (J.cochainEquiv q).ofSubmodules _ _ (J.cocycles_image q)

theorem cyclesEquiv_apply (z : J.cocycles q) (c : Ground ε) :
    ((J.cyclesEquiv q z).val c).val = J.all.inclusion q (z.val.val c) := rfl

theorem cyclesEquiv_incoming (f : J.cochains q) :
    J.cyclesEquiv (q+1) (J.incoming q f) = J.model.incoming q (J.cochainEquiv q f) :=
  Subtype.ext (J.cochainEquiv_δ f)

theorem boundaries_image (q : ℕ) :
    (J.boundaries q).map (J.cyclesEquiv q).toLinearMap = J.model.termBoundaries q := by
  cases q with
  | zero => rw [boundaries,Alternate.Model.termBoundaries,Submodule.map_bot]
  | succ n =>
    rw [boundaries,Alternate.Model.termBoundaries]
    apply le_antisymm
    · rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
      exact ⟨_,(J.cyclesEquiv_incoming f).symm⟩
    rintro _ ⟨g,rfl⟩
    obtain ⟨f,rfl⟩ := (J.cochainEquiv n).surjective g
    exact ⟨_,⟨f,rfl⟩,J.cyclesEquiv_incoming f⟩

def cohomologyEquiv (q : ℕ) :=
  Submodule.Quotient.equiv (R := K) (M := J.cocycles q) (N := J.model.TermCycles q) (J.boundaries q) (J.model.termBoundaries q)
    (J.cyclesEquiv q) (J.boundaries_image q)

theorem cohomologyEquiv_apply (z : J.cocycles q) :
    J.cohomologyEquiv q (J.cls q z) = J.model.termClass q (J.cyclesEquiv q z) := rfl

variable [CharP K 2]

def derived (q : ℕ) : J.Cohomology q ≃ₗ[K] J.model.grade q :=
  (J.cohomologyEquiv q).trans (J.model.termDerived q)

theorem lift (z : J.cocycles q) :
    ∃ F : J.model.cycles, J.model.Raises J.model F.val q ∧
      (∀ c, F.val (J.model.start c) = J.all.inclusion q (z.val.val c)) ∧
      (J.derived q (J.cls q z)).val = J.model.cls F :=
  J.model.termLift (J.cyclesEquiv q z)

theorem composition (z : J.cocycles p) (w : J.cocycles q) (F : J.model.cycles)
    (hF : J.model.Raises J.model F.val p)
    (he : ∀ c, F.val (J.model.start c) = J.all.inclusion p (z.val.val c))
    (v : J.cocycles (p+q))
    (hv : ∀ c, J.all.inclusion (p+q) (v.val.val c) = F.val (J.all.inclusion q (w.val.val c))) :
    (J.derived (p+q) (J.cls _ v)).val = (J.derived p (J.cls _ z)).val * (J.derived q (J.cls _ w)).val :=
  J.model.termComposition (J.cyclesEquiv p z) (J.cyclesEquiv q w) F hF he (J.cyclesEquiv _ v) hv

end FiniteResolution

end
end CharTwo.Bar.Yoneda.Rational
