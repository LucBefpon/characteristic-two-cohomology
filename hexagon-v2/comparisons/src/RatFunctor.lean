import RatResolution
import RatShift
import RatConnecting

/-!
# Functorial injective resolutions and their fixed-vector complexes

Starting with X, iterate the cokernel of X → Hom_K(D,X), where D is
the convolution dual. The differential is projection followed by the
next embedding. No characteristic assumption is needed.
-/

noncomputable section
namespace CharTwo.RatCoh
open Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [Module.Finite K A] {X Y Z : Rep G}

def stage (X : Rep G) : ℕ → Rep G
  | 0 => X
  | n+1 => shift (stage X n)

def stageMap (f : Mor X Y) : (n : ℕ) → Mor (stage X n) (stage Y n)
  | 0 => f
  | n+1 => shiftMap (stageMap f n)

theorem stageMap_id (X : Rep G) (n : ℕ) :
    stageMap (LinearMap.id : Mor X X) n = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (congrArg (fun t : Mor (stage X n) (stage X n) => shiftMap t) ih).trans
      (shiftMap_id (stage X n))

theorem stageMap_comp (g : Mor Y Z) (f : Mor X Y) (n : ℕ) :
    stageMap (g.comp f) n = (stageMap g n).comp (stageMap f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (congrArg (fun t : Mor (stage X n) (stage Z n) => shiftMap t) ih).trans
      (shiftMap_comp _ _)

theorem stageMap_add (g f : Mor X Y) (n : ℕ) :
    stageMap (g+f) n = stageMap g n + stageMap f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (congrArg (fun t : Mor (stage X n) (stage Y n) => shiftMap t) ih).trans
      (shiftMap_add _ _)

def stageShort (s : Short X Y Z) : (n : ℕ) → Short (stage X n) (stage Y n) (stage Z n)
  | 0 => s
  | n+1 => (stageShort s n).shifted

theorem stageShort_i (s : Short X Y Z) (n : ℕ) : (stageShort s n).i = stageMap s.i n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t : Mor (stage X n) (stage Y n) => shiftMap t) ih

theorem stageShort_p (s : Short X Y Z) (n : ℕ) : (stageShort s n).p = stageMap s.p n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t : Mor (stage Y n) (stage Z n) => shiftMap t) ih

def step (X : Rep G) (n : ℕ) : Mor (E (stage X n)) (E (stage X (n+1))) :=
  (embed (shift (stage X n))).comp (project (stage X n))

theorem step_ker (X : Rep G) (n : ℕ) (x : (E (stage X n)).space) :
    step X n x = 0 ↔ ∃ y, embed (stage X n) y = x := by
  change embed (shift (stage X n)) (project _ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (embed_mono _), project_ker]

theorem step_natural (f : Mor X Y) (n : ℕ) (x : (E (stage X n)).space) :
    step Y n (Emap (stageMap f n) x) = Emap (stageMap f (n+1)) (step X n x) := by
  change embed (shift (stage Y n)) (project _ (Emap (stageMap f n) x)) =
    Emap (shiftMap (stageMap f n)) (embed (shift (stage X n)) (project _ x))
  rw [embed_natural, shiftMap_project]

def resolve (X : Rep G) : IRes X where
  obj n := E (stage X n)
  j := embed X
  d := step X
  mono := embed_mono X
  exact₀ := by
    ext x
    exact (step_ker X 0 x).symm
  exact n := by
    ext x
    rw [LinearMap.mem_ker, step_ker]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨project (stage X n) y, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := project_epi (stage X n) y
      exact ⟨z, congrArg (embed (stage X (n+1))) hz⟩
  inj n := injE _

abbrev cochains (X : Rep G) := (resolve X).inv

def cochainMap (f : Mor X Y) : Cpx.Map (cochains X) (cochains Y) where
  f n := fixedMap (Emap (stageMap f n))
  comm n x := Subtype.ext (step_natural f n x.val)

theorem cochainMap_id (X : Rep G) (n : ℕ) (x : (cochains X).V n) :
    (cochainMap (LinearMap.id : Mor X X)).f n x = x := by
  apply Subtype.ext
  change Emap (stageMap (LinearMap.id : Mor X X) n) x.val = x.val
  rw [stageMap_id, Emap_id]
  rfl

theorem cochainMap_comp (g : Mor Y Z) (f : Mor X Y) (n : ℕ) (x : (cochains X).V n) :
    (cochainMap (g.comp f)).f n x = (cochainMap g).f n ((cochainMap f).f n x) := by
  apply Subtype.ext
  change Emap (stageMap (g.comp f) n) x.val = _
  rw [stageMap_comp, Emap_comp]
  rfl

theorem cochainMap_add (g f : Mor X Y) (n : ℕ) (x : (cochains X).V n) :
    (cochainMap (g+f)).f n x = (cochainMap g).f n x + (cochainMap f).f n x := by
  apply Subtype.ext
  change Emap (stageMap (g+f) n) x.val = _
  rw [stageMap_add, Emap_add]
  rfl

/-- Fixed vectors do not preserve arbitrary epimorphisms. Surjectivity
here follows from the split epimorphism on each coinduced term. -/
def cochainSES (s : Short X Y Z) : Cpx.SES (cochains X) (cochains Y) (cochains Z) where
  i := cochainMap s.i
  p := cochainMap s.p
  mono n := by
    change Function.Injective (fixedMap (Emap (stageMap s.i n)))
    rw [← stageShort_i]
    exact fixedMap_injective _ (Emap_mono (stageShort s n).mono)
  ker n y := by
    have h := (stageShort s n).coind.fixed_exact y
    change fixedMap (Emap (stageShort s n).p) y = 0 ↔
      ∃ x, fixedMap (Emap (stageShort s n).i) x = y at h
    rw [stageShort_p, stageShort_i] at h
    exact h
  epi n := by
    change Function.Surjective (fixedMap (Emap (stageMap s.p n)))
    rw [← stageShort_p]
    exact fixed_Emap_epi (stageShort s n).epi

/-- The augmentation gives the degree-zero identification naturally. -/
theorem zero_natural (f : Mor X Y) (x : fixed X) :
    (cochainMap f).onH 0 ((resolve X).degreeZero x) =
      (resolve Y).degreeZero (fixedMap f x) := by
  apply congrArg ((cochains Y).cls 0)
  exact Subtype.ext (Subtype.ext (embed_natural f x.val))

end CharTwo.RatCoh
