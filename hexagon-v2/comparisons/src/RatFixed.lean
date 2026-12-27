import CharTwo.BarAlternateDual

/-!
# Fixed vectors in all rational modules of a finite affine group scheme

We use the release's unrestricted right comodules. The equalizer below
tests the generic point, including when the scheme is nonreduced.
The dual action is only a way of writing the intertwining condition.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup Bar.Resolution
open scoped TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
attribute [local instance] Rep.action Rep.tower

/-- A morphism of rational modules, using the action induced by the coaction. -/
abbrev Mor (X Y : Rep G) := X.space →ₗ[G.Dual] Y.space

def fixed (X : Rep G) : Submodule K X.space where
  carrier := {x | X.rep.coact x = x ⊗ₜ[K] (1 : A)}
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero, TensorProduct.zero_tmul]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hx, hy, TensorProduct.add_tmul]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, hx, TensorProduct.smul_tmul']

theorem fixed_iff_points (X : Rep G) (x : X.space) :
    x ∈ fixed X ↔ ∀ (R : Type) [CommRing R] [Algebra K R] (g : G.Point R),
      TensorProduct.map LinearMap.id g.eval.toLinearMap (X.rep.coact x) = x ⊗ₜ[K] (1 : R) := by
  constructor
  · intro h R _ _ g
    change X.rep.coact x = _ at h
    rw [h, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, map_one]
  · intro h
    have e := h A G.generic
    change TensorProduct.map LinearMap.id LinearMap.id (X.rep.coact x) = _ at e
    rw [TensorProduct.map_id, LinearMap.id_apply] at e
    exact e

variable [Module.Finite K A]

theorem fixed_iff (X : Rep G) (x : X.space) :
    x ∈ fixed X ↔ ∀ a : G.Dual, a • x = Dual.augmentation G a • x := by
  constructor
  · intro h a
    change X.rep.coact x = _ at h
    change Bar.FiniteGroup.slice a.lin (X.rep.coact x) = _
    rw [h, slice_simple, Dual.augmentation_apply]
  · intro h
    apply slice_separates
    intro u
    rw [slice_simple]
    exact h (Dual.ofLin G u)

variable {X Y Z : Rep G}

theorem mor_intertwines (f : Mor X Y) :
    X.rep.Intertwines Y.rep (f.restrictScalars K) :=
  (X.equiv_iff Y _).mpr ⟨f, rfl, fun _ h => LinearMap.ext fun x => LinearMap.congr_fun h x⟩

def fixedMap (f : Mor X Y) : fixed X →ₗ[K] fixed Y :=
  ((f.restrictScalars K).comp (fixed X).subtype).codRestrict _ fun x => by
    apply (fixed_iff Y _).mpr
    intro a
    change a • f x.val = Dual.augmentation G a • f x.val
    rw [← f.map_smul, (fixed_iff X _).mp x.property, f.map_smul_of_tower]

@[simp] theorem fixedMap_apply (f : Mor X Y) (x : fixed X) :
    (fixedMap f x).val = f x.val := rfl

theorem fixedMap_comp (f : Mor X Y) (g : Mor Y Z) :
    fixedMap (g.comp f) = (fixedMap g).comp (fixedMap f) := rfl

theorem fixedMap_id (X : Rep G) :
    fixedMap (X := X) (Y := X) LinearMap.id = LinearMap.id := rfl

theorem fixedMap_injective (f : Mor X Y) (hf : Function.Injective f) :
    Function.Injective (fixedMap f) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

/-- The one-dimensional trivial coefficient object, in the same space as
the initial arrow of the release's RationalTerms. -/
def unitRep (G : AffineGroup K A) : Rep G where
  space := Ground (Dual.augmentation G)
  rep := Bar.FiniteGroup.trivial G

theorem unit_fixed (G : AffineGroup K A) (x : (unitRep G).space) :
    x ∈ fixed (unitRep G) := trivial_coact G x

local notation "ε" => Dual.augmentation G

/-- Evaluation at 1 is canonical for every coefficient module. -/
def vectorHom (X : Rep G) : fixed X ≃ₗ[K] (Ground ε →ₗ[G.Dual] X.space) where
  toFun x := {
    toFun := fun c => val ε c • x.val
    map_add' := fun c d => add_smul (val ε c) (val ε d) x.val
    map_smul' := fun a c => by
      change val ε (a • c) • x.val = a • (val ε c • x.val)
      rw [val_act, smul_comm a, (fixed_iff X _).mp x.property, mul_comm, mul_smul] }
  invFun f := ⟨f (generator ε), (fixed_iff X _).mpr fun a => by
    rw [← f.map_smul, generator_act, f.map_smul_of_tower]⟩
  left_inv x := Subtype.ext (one_smul K x.val)
  right_inv f := by
    apply LinearMap.ext
    intro c
    change val ε c • f (generator ε) = f c
    rw [← f.map_smul_of_tower, generator_smul]
  map_add' x y := LinearMap.ext fun c => smul_add (val ε c) x.val y.val
  map_smul' a x := LinearMap.ext fun c => smul_comm (val ε c) a x.val

theorem vectorHom_apply (X : Rep G) (x : fixed X) (c : Ground ε) :
    vectorHom X x c = val ε c • x.val := rfl

theorem vectorHom_one (X : Rep G) (x : fixed X) : vectorHom X x (generator ε) = x.val :=
  one_smul K x.val

theorem vectorHom_natural (f : Mor X Y) (x : fixed X) :
    vectorHom Y (fixedMap f x) = f.comp (vectorHom X x) :=
  LinearMap.ext fun c => (f.map_smul_of_tower (val ε c) x.val).symm

/-- A short exact sequence in rational representations. -/
structure Short (X Y Z : Rep G) where
  i : Mor X Y
  p : Mor Y Z
  mono : Function.Injective i
  exact : LinearMap.range i = LinearMap.ker p
  epi : Function.Surjective p

namespace Short
variable (s : Short X Y Z)

omit [Module.Finite K A] in
theorem ker (y : Y.space) : s.p y = 0 ↔ ∃ x, s.i x = y := by
  rw [← LinearMap.mem_ker, ← s.exact]
  rfl

omit [Module.Finite K A] in
theorem pi (x : X.space) : s.p (s.i x) = 0 := (s.ker _).mpr ⟨x, rfl⟩

theorem fixed_exact (y : fixed Y) :
    fixedMap s.p y = 0 ↔ ∃ x, fixedMap s.i x = y := by
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (s.ker y.val).mp (congrArg Subtype.val hy)
    refine ⟨⟨x, (fixed_iff X x).mpr ?_⟩, Subtype.ext hx⟩
    intro a
    apply s.mono
    rw [map_smul, s.i.map_smul_of_tower, hx, (fixed_iff Y _).mp y.property]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (s.pi _)

end Short
end CharTwo.RatCoh
