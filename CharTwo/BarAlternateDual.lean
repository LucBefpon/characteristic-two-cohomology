import CharTwo.BarAlternateTerms
import CharTwo.BarRepresentation

/-!
# Injectivity and comparison maps in rational representations

Both the extension property and all the Hom spaces correspond under
the finite group scheme's equivalence with modules over its dual.
The representation spaces may be infinite-dimensional.
-/

namespace CharTwo.Bar.Alternate
noncomputable section
open FiniteGroup AffineGroup Resolution
set_option autoImplicit false

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
  (G : AffineGroup K A) [Module.Finite K A]

theorem module_injective_iff [Module G.Dual M] [IsScalarTower K G.Dual M] :
    IsInjectiveModule G.Dual M ↔ IsInjective G (ofModule G M) := by
  refine ⟨injective_of_module G,?_⟩
  intro h U W _ _ _ _ j hj f
  let : Module K U := Module.compHom U (algebraMap K G.Dual)
  let : Module K W := Module.compHom W (algebraMap K G.Dual)
  let : IsScalarTower K G.Dual U := IsScalarTower.of_compHom K G.Dual U
  let : IsScalarTower K G.Dual W := IsScalarTower.of_compHom K G.Dual W
  obtain ⟨g,hg,he⟩ := h (ofModule G U) (ofModule G W) (j.restrictScalars K)
    (equivariant G j) hj (f.restrictScalars K) (equivariant G f)
  obtain ⟨t,rfl⟩ := (equivariant_iff G g).mp hg
  exact ⟨t,LinearMap.ext fun x => LinearMap.congr_fun he x⟩

/-- A rational representation bundled with its vector space. -/
structure Rep (G : AffineGroup K A) where
  space : Type
  [group : AddCommGroup space]
  [scalar : Module K space]
  rep : Comodule G space

attribute [instance] Rep.group Rep.scalar

namespace Rep
variable {G} (X Y : Rep G)

@[instance_reducible] def action : Module G.Dual X.space :=
  Module.compHom X.space X.rep.action.toRingHom

attribute [local instance] action

omit [Module.Finite K A] in
theorem tower : IsScalarTower K G.Dual X.space :=
  IsScalarTower.of_algebraMap_smul fun c w =>
    show X.rep.action (algebraMap K G.Dual c) w = c • w by rw [X.rep.action.commutes]; rfl

attribute [local instance] tower

def obj : Yoneda.Obj G.Dual := ⟨X.space⟩

theorem rational : ofModule G X.space = X.rep := by
  rw [ofModule,← ofAction_action G X.rep]
  congr 1

theorem inj_iff : IsInjective G X.rep ↔ IsInjectiveModule G.Dual X.obj.V := by
  rw [← X.rational]
  exact (module_injective_iff G (M := X.space)).symm

theorem equiv_iff (f : X.space →ₗ[K] Y.space) :
    X.rep.Intertwines Y.rep f ↔ ∃! t : X.space →ₗ[G.Dual] Y.space, t.restrictScalars K = f := by
  rw [← X.rational,← Y.rational,equivariant_iff]
  refine ⟨?_,fun ⟨t,h,_⟩ => ⟨t,h⟩⟩
  rintro ⟨t,rfl⟩
  exact ⟨t,rfl,fun a ha => LinearMap.ext fun x => LinearMap.congr_fun ha x⟩

end Rep

/-- An ordinary injective resolution of the trivial rational
representation, in terms of the coactions alone. -/
structure RationalTerms (G : AffineGroup K A) [Module.Finite K A] where
  obj : ℕ → Rep G
  start : Ground (Dual.augmentation G) →ₗ[K] (obj 0).space
  d : ∀ n, (obj n).space →ₗ[K] (obj (n+1)).space
  start_rep : (trivial G).Intertwines (obj 0).rep start
  d_rep : ∀ n, (obj n).rep.Intertwines (obj (n+1)).rep (d n)
  mono : Function.Injective start
  exact₀ : LinearMap.range start = LinearMap.ker (d 0)
  exact : ∀ n, LinearMap.range (d n) = LinearMap.ker (d (n+1))
  injective : ∀ n, IsInjective G (obj n).rep

namespace RationalTerms
variable {G} (J : RationalTerms G)

attribute [local instance] Rep.action Rep.tower

def aug : Ground (Dual.augmentation G) →ₗ[G.Dual] (J.obj 0).space where
  toFun := J.start
  map_add' := map_add J.start
  map_smul' u x := by
    have h := ((Comodule.intertwines_iff _ _ _).mp J.start_rep) u x
    rw [FiniteGroup.trivial,ofModule_action] at h
    exact h.symm

def step (n : ℕ) : (J.obj n).space →ₗ[G.Dual] (J.obj (n+1)).space where
  toFun := J.d n
  map_add' := map_add (J.d n)
  map_smul' u x := (((Comodule.intertwines_iff _ _ _).mp (J.d_rep n)) u x).symm

def terms : Terms (Dual.augmentation G) where
  obj n := (J.obj n).obj
  start := J.aug
  d := J.step
  mono := J.mono
  exact₀ := by
    ext x
    exact SetLike.ext_iff.mp J.exact₀ x
  exact n := by
    ext x
    exact SetLike.ext_iff.mp (J.exact n) x
  injective n := (J.obj n).inj_iff.mp (J.injective n)

abbrev model := J.terms.model

theorem start_eq : J.aug.restrictScalars K = J.start := rfl

theorem step_eq (n : ℕ) : (J.step n).restrictScalars K = J.d n := rfl

theorem model_start (c : Ground (Dual.augmentation G)) :
    J.model.start c = J.terms.incl 0 (J.start c) := rfl

theorem model_d (n : ℕ) (x : (J.obj n).space) :
    J.model.d (J.terms.incl n x) = J.terms.incl (n+1) (J.d n x) := J.terms.model_d n x

end RationalTerms

end
end CharTwo.Bar.Alternate
