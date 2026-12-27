import PhaseTwo.ManuscriptPicardForm

/-!
# Top alternating multiderivations and their dual

The dual of the module of top alternating multiderivations is the
double-dual presentation of top differential forms on a normal variety.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical
open Module CharTwo CharTwo.AffineGroup.OrbitRank
open _root_.PhaseTwo.ManuscriptVolume _root_.PhaseTwo.OrbitFieldGradedLocal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K R A ι : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {p : R →ₐ[K] K} {f : R →ₐ[K] A}

def poly (K ι R : Type) [Field K] [CommRing R] [Algebra K R] :
    Submodule R ((ι → R) → R) where
  carrier := {J | Jacobian K J}
  zero_mem' := by
    constructor <;> intros <;> simp
  add_mem' := by
    rintro J L (h : Jacobian K J) (g : Jacobian K L)
    constructor
    · intro s i a b
      simp only [Pi.add_apply,h.add,g.add]
      abel
    · intro s i a b
      simp only [Pi.add_apply,h.mul,g.mul]
      ring
    · intro s i a
      simp only [Pi.add_apply,h.constant,g.constant,zero_add]
    intro s i j he
    simp only [Pi.add_apply,h.repeat' _ _ _ he,g.repeat' _ _ _ he,zero_add]
  smul_mem' := by
    rintro a J (h : Jacobian K J)
    constructor
    · intro s i x y
      simp only [Pi.smul_apply,smul_eq_mul,h.add,mul_add]
    · intro s i x y
      simp only [Pi.smul_apply,smul_eq_mul,h.mul]
      ring
    · intro s i x
      simp only [Pi.smul_apply,smul_eq_mul,h.constant,mul_zero]
    intro s i j he
    simp only [Pi.smul_apply,smul_eq_mul,h.repeat' _ _ _ he,mul_zero]

abbrev canonical (K ι R : Type) [Field K] [CommRing R] [Algebra K R] :=
  Module.Dual R (poly K ι R)

theorem poly_at (J : poly K ι R) (p : R →ₐ[K] K) : At p (fun x => p (J.val x)) := by
  have h : Jacobian K J.val := J.property
  constructor
  · intro s i a b
    rw [h.add,map_add]
  · intro s i a b
    rw [h.mul,map_add,map_mul,map_mul]
  · intro s i a
    rw [h.constant,map_zero]
  intro s i j he
  rw [h.repeat' _ _ _ he,map_zero]

structure Along (f : R →ₐ[K] A) (J : (ι → R) → A) : Prop where
  add : ∀ x i a b, J (Function.update x i (a+b)) =
    J (Function.update x i a) + J (Function.update x i b)
  mul : ∀ x i a b, J (Function.update x i (a*b)) =
    f a * J (Function.update x i b) + f b * J (Function.update x i a)
  constant : ∀ x i (b : K), J (Function.update x i (algebraMap K R b)) = 0
  repeat' : ∀ x i j, i ≠ j → J (Function.update x i (x j)) = 0

variable {J : (ι → R) → A}

theorem Along.point (h : Along f J) (g : A →ₐ[K] K) : At (g.comp f) (fun x => g (J x)) := by
  constructor
  · intro s i a b
    rw [h.add,map_add]
  · intro s i a b
    rw [h.mul,map_add,map_mul,map_mul,AlgHom.comp_apply,AlgHom.comp_apply]
  · intro s i a
    rw [h.constant,map_zero]
  intro s i j he
  rw [h.repeat' _ _ _ he,map_zero]

theorem Along.adapt (h : Along f J) (hf : Function.Injective f)
    {a : A} {L : (ι → R) → R} (he : ∀ s, f (L s) = a * J s) : L ∈ poly K ι R := by
  constructor
  · intro s i x y
    apply hf
    rw [map_add,he,he,he,h.add,mul_add]
  · intro s i x y
    apply hf
    rw [map_add,map_mul,map_mul,he,he,he,h.mul]
    ring
  · intro s i b
    apply hf
    rw [he,h.constant,mul_zero,map_zero]
  intro s i j hij
  apply hf
  rw [he,h.repeat' _ _ _ hij,mul_zero,map_zero]

variable [Fintype ι]

def volume (D : ι → R →ₗ[K] A) (s : ι → R) : A := (gradient D s).det

theorem volume_along {D : ι → R →ₗ[K] A}
    (hd : ∀ i x y, D i (x*y) = f x * D i y + f y * D i x)
    (hb : ∀ i (a : K), D i (algebraMap K R a) = 0) :
    Along f (volume D) := by
  constructor
  · intro s i a b
    simp only [volume,gradient_update,← Matrix.det_updateRow_add,map_add,Pi.add_def]
  · intro s i a b
    simp only [volume,gradient_update,← Matrix.det_updateRow_smul,← Matrix.det_updateRow_add]
    simp only [hd,Pi.add_def,Pi.smul_def,smul_eq_mul]
  · intro s i b
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [gradient,hb]
  intro s i j hne
  rw [volume,gradient_update]
  exact Matrix.det_updateRow_eq_zero (M := gradient D s) (Ne.symm hne)

end PhaseTwo.ManuscriptPicard
