import CharTwo.BarFiniteYonedaResolution
import CharTwo.BarAlternateRational
import CharTwo.BarAlternateTermHom

/-!
# Hom from the trivial representation in a finite rational resolution

The cochains here consist literally of linear maps into the given
finite-dimensional terms satisfying the coaction identity. Their
differential is postcomposition with the given arrows. Inclusion
of a term into the direct sum gives a cochain equivalence with the
distribution-module model.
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


def cochains (n : ℕ) : Submodule K (Ground ε →ₗ[K] (J.obj n).space) where
  carrier := {f | (FiniteGroup.trivial G).Intertwines (J.obj n).rep f}
  zero_mem' := by
    apply (Comodule.intertwines_iff _ _ _).mpr
    intro u x
    exact map_zero _
  add_mem' := by
    intro f g hf hg
    apply (Comodule.intertwines_iff _ _ _).mpr
    intro u x
    exact (map_add _ _ _).trans (congrArg₂ (· + ·)
      ((Comodule.intertwines_iff _ _ f).mp hf u x) ((Comodule.intertwines_iff _ _ g).mp hg u x))
  smul_mem' := by
    intro c f hf
    apply (Comodule.intertwines_iff _ _ _).mpr
    intro u x
    exact (map_smul _ _ _).trans (congrArg (c • ·) ((Comodule.intertwines_iff _ _ f).mp hf u x))

theorem mem_cochains (n : ℕ) (f : Ground ε →ₗ[K] (J.obj n).space) :
    f ∈ J.cochains n ↔ ∀ c, (J.obj n).rep.coact (f c) =
      TensorProduct.map f LinearMap.id ((FiniteGroup.trivial G).coact c) := Iff.rfl

theorem cochains_finite (n : ℕ) : Module.Finite K (J.cochains n) := by
  let _ := J.finite n
  let _ : Module.Finite K (Ground ε) := inferInstanceAs (Module.Finite K K)
  infer_instance

def δ (n : ℕ) : J.cochains n →ₗ[K] J.cochains (n+1) where
  toFun f := ⟨(J.d n).comp f.val,by
    apply (Comodule.intertwines_iff _ _ _).mpr
    intro u c
    exact ((Comodule.intertwines_iff _ _ _).mp (J.d_rep n) u _).trans
      (congrArg (J.d n) ((Comodule.intertwines_iff _ _ _).mp f.property u c))⟩
  map_add' _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' c f := Subtype.ext (LinearMap.ext fun x => map_smul (J.d n) c _)

theorem δ_apply (f : J.cochains n) (c : Ground ε) : (J.δ n f).val c = J.d n (f.val c) := rfl

theorem δ_sq (f : J.cochains n) : J.δ (n+1) (J.δ n f) = 0 := by
  refine Subtype.ext (LinearMap.ext fun c => ?_)
  change J.d (n+1) (J.d n (f.val c)) = 0
  rw [← LinearMap.mem_ker,← J.exact]
  exact ⟨f.val c,rfl⟩

attribute [local instance] Alternate.Rep.action Alternate.Rep.tower

def direct (f : J.cochains n) : Ground ε →ₗ[G.Dual] (J.obj n).space where
  toFun := f.val
  map_add' := map_add f.val
  map_smul' u c := by
    have h := (Comodule.intertwines_iff _ _ _).mp f.property u c
    rw [FiniteGroup.trivial,ofModule_action] at h
    exact h.symm

def intoTerm (n : ℕ) : J.cochains n →ₗ[K] J.model.TermHom n where
  toFun f := (J.all.terms.incl n).rangeRestrict.comp (J.direct f)
  map_add' f g := LinearMap.ext fun c => Subtype.ext (map_add (J.all.inclusion n) (f.val c) (g.val c))
  map_smul' s f := LinearMap.ext fun c => Subtype.ext (map_smul (J.all.inclusion n) s (f.val c))

theorem intoTerm_apply (f : J.cochains n) (c : Ground ε) :
    (J.intoTerm n f c).val = J.all.inclusion n (f.val c) := rfl

theorem intoTerm_bijective (n : ℕ) : Function.Bijective (J.intoTerm n) := by
  constructor
  · intro f g h
    refine Subtype.ext (LinearMap.ext fun c => J.all.inclusion_injective n ?_)
    exact congrArg Subtype.val (LinearMap.congr_fun h c)
  intro F
  let g : Ground ε →ₗ[G.Dual] (J.obj n).space :=
    (J.all.terms.coord n).comp ((J.model.term n).subtype.comp F)
  have hg : (FiniteGroup.trivial G).Intertwines (J.obj n).rep (g.restrictScalars K) := by
    rw [← (J.obj n).rational]
    exact equivariant G g
  refine ⟨⟨g.restrictScalars K,hg⟩,LinearMap.ext fun c => Subtype.ext ?_⟩
  change J.all.terms.incl n (J.all.terms.coord n (F c).val) = (F c).val
  obtain ⟨y,hy⟩ := (F c).property
  rw [← hy,J.all.terms.coord_incl]

def cochainEquiv (n : ℕ) : J.cochains n ≃ₗ[K] J.model.TermHom n :=
  LinearEquiv.ofBijective _ (J.intoTerm_bijective n)

theorem cochainEquiv_apply (f : J.cochains n) (c : Ground ε) :
    (J.cochainEquiv n f c).val = J.all.inclusion n (f.val c) := rfl

theorem cochainEquiv_δ (f : J.cochains n) :
    J.cochainEquiv (n+1) (J.δ n f) = J.model.homD n (J.cochainEquiv n f) :=
  LinearMap.ext fun c => Subtype.ext (J.all.inclusion_d n (f.val c)).symm

end FiniteResolution

end
end CharTwo.Bar.Yoneda.Rational
