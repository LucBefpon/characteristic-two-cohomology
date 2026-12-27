import RatCoind

/-!
# The exact, functorial cokernel of the coinduction unit

This is the step used for each successive term of the resolution.
-/

noncomputable section
namespace CharTwo.RatCoh
open Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

section
variable {R U V W : Type} [Ring R] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module R U] [Module R V] [Module R W]

/-- Descent along a surjection, for left modules over any ring. -/
def descend (p : U →ₗ[R] V) (hp : Function.Surjective p) (f : U →ₗ[R] W)
    (h : ∀ x, p x = 0 → f x = 0) : V →ₗ[R] W :=
  ((LinearMap.ker p).liftQ f (fun x hx => LinearMap.mem_ker.mpr (h x hx))).comp
    (p.quotKerEquivOfSurjective hp).symm.toLinearMap

theorem descend_apply (p : U →ₗ[R] V) (hp : Function.Surjective p) (f : U →ₗ[R] W)
    (h : ∀ x, p x = 0 → f x = 0) (x : U) : descend p hp f h (p x) = f x := by
  rw [descend, LinearMap.comp_apply, LinearEquiv.coe_coe, p.quotKerEquivOfSurjective_symm_apply]
  rfl

end

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [Module.Finite K A] {X Y Z : Rep G}

def shift (X : Rep G) : Rep G where
  space := (E X).space ⧸ LinearMap.range (embed X)
  rep := ofModule G _

def project (X : Rep G) : Mor (E X) (shift X) where
  toFun := (LinearMap.range (embed X)).mkQ
  map_add' := map_add _
  map_smul' a x :=
    ((LinearMap.range (embed X)).mkQ.map_smul a x).trans
      (ofModule_action G a ((LinearMap.range (embed X)).mkQ x)).symm

theorem project_epi (X : Rep G) : Function.Surjective (project X) :=
  (LinearMap.range (embed X)).mkQ_surjective

theorem project_ker (x : (E X).space) : project X x = 0 ↔ ∃ y, embed X y = x :=
  Submodule.Quotient.mk_eq_zero _

theorem project_embed (x : X.space) : project X (embed X x) = 0 := (project_ker _).mpr ⟨x,rfl⟩

def standardShort (X : Rep G) : Short X (E X) (shift X) where
  i := embed X
  p := project X
  mono := embed_mono X
  exact := by
    ext x
    exact (project_ker x).symm
  epi := project_epi X

def shiftMap (f : Mor X Y) : Mor (shift X) (shift Y) :=
  descend (project X) (project_epi X) ((project Y).comp (Emap f)) (by
    intro x hx
    obtain ⟨z, rfl⟩ := (project_ker x).mp hx
    rw [LinearMap.comp_apply, embed_natural, project_embed])

theorem shiftMap_project (f : Mor X Y) (x : (E X).space) :
    shiftMap f (project X x) = project Y (Emap f x) := descend_apply _ _ _ _ x

theorem shiftMap_id (X : Rep G) : shiftMap (LinearMap.id : Mor X X) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := project_epi X x
  rw [shiftMap_project, Emap_id]
  rfl

theorem shiftMap_comp (g : Mor Y Z) (f : Mor X Y) :
    shiftMap (g.comp f) = (shiftMap g).comp (shiftMap f) := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := project_epi X x
  rw [shiftMap_project, LinearMap.comp_apply, shiftMap_project, shiftMap_project, Emap_comp]
  rfl

theorem shiftMap_add (g f : Mor X Y) : shiftMap (g + f) = shiftMap g + shiftMap f := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := project_epi X x
  rw [shiftMap_project, LinearMap.add_apply, shiftMap_project, shiftMap_project,
    Emap_add, LinearMap.add_apply, map_add]

theorem shiftMap_mono {f : Mor X Y} (hf : Function.Injective f) :
    Function.Injective (shiftMap f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x, rfl⟩ := project_epi X z
  rw [shiftMap_project, project_ker] at hz
  obtain ⟨y, hy⟩ := hz
  have he : y = f (value x 1) := by
    have h := congrArg (fun t => value t 1) hy
    change value (embed Y y) 1 = value (Emap f x) 1 at h
    rwa [value_embed, one_smul, value_Emap] at h
  exact (project_ker _).mpr ⟨value x 1, Emap_mono hf
    ((embed_natural f _).trans ((congrArg (embed Y) he.symm).trans hy))⟩

theorem shiftMap_epi {f : Mor X Y} (hf : Function.Surjective f) :
    Function.Surjective (shiftMap f) := by
  intro z
  obtain ⟨y, rfl⟩ := project_epi Y z
  obtain ⟨x, rfl⟩ := Emap_epi hf y
  exact ⟨project X x, shiftMap_project f x⟩

theorem shiftMap_ker (s : Short X Y Z) (y : (shift Y).space) :
    shiftMap s.p y = 0 ↔ ∃ x, shiftMap s.i x = y := by
  constructor
  · obtain ⟨v, rfl⟩ := project_epi Y y
    rw [shiftMap_project, project_ker]
    rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := s.epi z
    have e : Emap s.p (v - embed Y w) = 0 := by
      rw [map_sub, embed_natural, hz, sub_self]
    obtain ⟨u, hu⟩ := (Emap_ker s _).mp e
    exact ⟨project X u, by rw [shiftMap_project, hu, map_sub, project_embed, sub_zero]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := project_epi X x
    rw [shiftMap_project, shiftMap_project, (Emap_ker s _).mpr ⟨v, rfl⟩, map_zero]

def Short.shifted (s : Short X Y Z) : Short (shift X) (shift Y) (shift Z) where
  i := shiftMap s.i
  p := shiftMap s.p
  mono := shiftMap_mono s.mono
  exact := by
    ext y
    exact (shiftMap_ker s y).symm
  epi := shiftMap_epi s.epi

end CharTwo.RatCoh
