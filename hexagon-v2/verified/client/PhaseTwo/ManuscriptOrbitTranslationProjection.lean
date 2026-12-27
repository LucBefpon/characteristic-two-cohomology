import PhaseTwo.ManuscriptOrbitTranslationPreimage

/-!
# Coefficients of the right action on the coordinate ring

The coefficient operator is defined before normalization. Invariance is
a universal tensor identity, so a nonzero invariant denominator can be
cancelled even over test algebras with nilpotents.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}

variable {j : D.Hom Y} {a b : A}

def leftPoint (D : AffineGroup K B) (R : Type) [CommRing R] [Algebra K R] :
    D.Point (B ⊗[K] R) := ⟨includeLeft⟩

def rightPoint (B : Type) [CommRing B] [Algebra K B] (g : Y.Point R) :
    Y.Point (B ⊗[K] R) := Point.extend includeRight g

def co (j : D.Hom Y) : A →ₐ[K] B ⊗[K] A :=
  (rightPoint B Y.generic * j.point (leftPoint D A)).eval

def project (j : D.Hom Y) (μ : B →ₗ[K] K) : A →ₗ[K] A :=
  (slice μ).comp (co j).toLinearMap

theorem sliced_mul (μ : B →ₗ[K] K) (t : B ⊗[K] R) (r : R) :
    slice μ (t * (1 ⊗ₜ[K] r)) = slice μ t * r := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,add_mul]
  | tmul x y => rw [tmul_mul_tmul,mul_one,slice_tmul,slice_tmul,smul_mul_assoc]

theorem sliced_map (μ : B →ₗ[K] K) (f : A →ₐ[K] R) (t : B ⊗[K] A) :
    f (slice μ t) = slice μ (Algebra.TensorProduct.map (AlgHom.id K B) f t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y => rw [slice_tmul,Algebra.TensorProduct.map_tmul,slice_tmul,map_smul,AlgHom.id_apply]

theorem project_eval (j : D.Hom Y) (μ : B →ₗ[K] K) (g : Y.Point R) (a : A) :
    g.eval (project j μ a) = slice μ ((rightPoint B g * j.point (leftPoint D R)).eval a) := by
  let p := Algebra.TensorProduct.map (AlgHom.id K B) g.eval
  have hl : Point.extend p (leftPoint D A) = leftPoint D R := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change p (b ⊗ₜ[K] (1 : A)) = b ⊗ₜ[K] (1 : R)
    rw [show p = _ from rfl,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,map_one]
  have hr : Point.extend p (rightPoint B Y.generic) = rightPoint B g := by
    apply Point.ext
    apply AlgHom.ext
    intro c
    change p ((1 : B) ⊗ₜ[K] c) = (1 : B) ⊗ₜ[K] g.eval c
    rw [show p = _ from rfl,Algebra.TensorProduct.map_tmul,map_one]
  rw [project,LinearMap.comp_apply,AlgHom.toLinearMap_apply,sliced_map]
  change slice μ ((Point.extend p (rightPoint B Y.generic * j.point (leftPoint D A))).eval a) = _
  have hj : Point.extend p (j.point (leftPoint D A)) = j.point (leftPoint D R) :=
    congrArg j.point hl
  rw [map_mul,hr,hj]

theorem fixed_iff_co : Fixed j a ↔ co j a = 1 ⊗ₜ[K] a := by
  refine ⟨fun h => h _ (rightPoint B Y.generic) (leftPoint D A),?_⟩
  intro h R _ _ g d
  let p := productMap d.eval g.eval
  have hl : Point.extend p (leftPoint D A) = d := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change p (b ⊗ₜ[K] (1 : A)) = _
    rw [show p = _ from rfl,productMap_apply_tmul,map_one,mul_one]
  have hr : Point.extend p (rightPoint B Y.generic) = g := by
    apply Point.ext
    apply AlgHom.ext
    intro c
    change p ((1 : B) ⊗ₜ[K] c) = _
    rw [show p = _ from rfl,productMap_apply_tmul,map_one,one_mul]
  have he := congrArg p h
  change (Point.extend p (rightPoint B Y.generic * j.point (leftPoint D A))).eval a =
    p (1 ⊗ₜ[K] a) at he
  have hj : Point.extend p (j.point (leftPoint D A)) = j.point d := congrArg j.point hl
  rwa [map_mul,hr,hj,show p = _ from rfl,productMap_apply_tmul,map_one,one_mul] at he

theorem fixed_cancel [IsDomain A] (hb : b ≠ 0) (hf : Fixed j b) (ha : Fixed j (a*b)) :
    Fixed j a := by
  rw [fixed_iff_co] at hf ha ⊢
  rw [map_mul,hf] at ha
  apply slice_ext
  intro μ
  apply mul_right_cancel₀ hb
  rw [← sliced_mul,← sliced_mul,ha,tmul_mul_tmul,one_mul]

theorem project_mul (j : D.Hom Y) (μ : B →ₗ[K] K) (a : A) (hb : Fixed j b) :
    project j μ (a*b) = project j μ a * b := by
  change slice μ (co j (a*b)) = slice μ (co j a) * b
  rw [map_mul,fixed_iff_co.mp hb,sliced_mul]

theorem project_fixed (j : D.Hom Y) (μ : B →ₗ[K] K) (hμ : μ 1 = 1)
    (ha : Fixed j a) : project j μ a = a := by
  change slice μ (co j a) = a
  rw [fixed_iff_co.mp ha,slice_tmul,hμ,one_smul]

end PhaseTwo.ManuscriptOrbit.Translation
