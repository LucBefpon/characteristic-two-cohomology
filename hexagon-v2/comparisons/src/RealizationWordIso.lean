import RealizationWordCoordinates
import CharTwo.ChangeCoordinates
import CharTwo.FirstGroup

/-! # The common words determine a unique pinned affine-group isomorphism

Testing the coproduct on pairs proves compatibility in the tensor
product itself. The resulting morphisms act on all test algebras.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E) (P : Pins E)
variable {C : Type} [CommRing C] [Algebra L C] {H' : AffineGroup L C}
  {D' : H'.Flag} {E' : D'.Data} (e' : Match d E') (P' : Pins E')

theorem map_word (f : H.Hom H') (h : ∀ c : Letter d L, f.point (letter e P c) = letter e' P' c)
    (z : List (Letter d L)) : f.point (word e P z) = word e' P' z := by
  induction z with
  | nil => rw [word,word,map_one]
  | cons c z ih => rw [word,word,map_mul,h,ih]

theorem inverse_letter (i : H.Isomorphism H')
    (h : ∀ c : Letter d L, i.hom.point (letter e P c) = letter e' P' c) (c : Letter d L) :
    i.inv.point (letter e' P' c) = letter e P c := by
  rw [← h]
  exact congrArg (fun f : H.Hom H => f.point (letter e P c)) i.left

variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B] (g : Geometry E)
open Algebra.TensorProduct Construction.Hopf

include g in
theorem word_comul (p : C →ₐ[L] B)
    (h : ∀ (z : List (Letter d L)) (c : C), (word e P z).eval (p c) = (word e' P' z).eval c)
    (c : C) : H.Δ (p c) = Algebra.TensorProduct.map p p (H'.Δ c) := by
  have he (z) : (word e P z).eval.comp p = (word e' P' z).eval := AlgHom.ext (h z)
  apply (word_test e P g).prod (word_test e P g)
  rintro ⟨x,y⟩
  change productMap (word e P x).eval (word e P y).eval _ =
    productMap (word e P x).eval (word e P y).eval _
  rw [← Point.mul_eval,← word_append,h,word_append,Point.mul_eval,product_map,he,he]

include g in
theorem word_ext {f b : H.Hom H'}
    (h : ∀ c : Letter d L, f.point (letter e P c) = b.point (letter e P c)) : f = b := by
  apply Hom.ext
  apply AlgHom.ext
  intro a
  apply word_test e P g
  intro z
  have he : f.point (word e P z) = b.point (word e P z) := by
    induction z with
    | nil => rw [word,map_one,map_one]
    | cons c z ih => rw [word,map_mul,map_mul,h,ih]
  exact congrArg (fun x : H'.Point L => x.eval a) he

variable [Algebra.FiniteType L C] [IsDomain C] (g' : Geometry E')
include g g' in
theorem word_isomorphism : ∃! i : H.Isomorphism H',
    ∀ c : Letter d L, i.hom.point (letter e P c) = letter e' P' c := by
  obtain ⟨φ,h⟩ := word_coordinates e P e' P' g g'
  have hi (z : List (Letter d L)) (b : B) :
      (word e' P' z).eval (φ.symm b) = (word e P z).eval b := by
    rw [← h,φ.apply_symm_apply]
  let f : H.Hom H' := Hom.ofComul φ.toAlgHom (word_comul e P e' P' g _ h)
  let l : H'.Hom H := Hom.ofComul φ.symm.toAlgHom (word_comul e' P' e P g' _ hi)
  let i : H.Isomorphism H' := ⟨f,l,
    Hom.ext (AlgHom.ext fun b => φ.apply_symm_apply b),
    Hom.ext (AlgHom.ext fun c => φ.symm_apply_apply c)⟩
  have hh (c : Letter d L) : i.hom.point (letter e P c) = letter e' P' c := by
    rw [← singleton,← singleton]
    exact Point.ext (AlgHom.ext (h [c]))
  refine ⟨i,hh,?_⟩
  intro j hj
  have h₁ := word_ext e P g (f := j.hom) (b := i.hom) fun c => (hj c).trans (hh c).symm
  have h₂ := word_ext e' P' g' (f := j.inv) (b := i.inv) fun c =>
    (inverse_letter e P e' P' j hj c).trans (inverse_letter e P e' P' i hh c).symm
  exact Isomorphism.mk.injEq _ _ _ _ _ _ _ _ |>.mpr ⟨h₁,h₂⟩

#print axioms word_comul
#print axioms word_isomorphism
end PhaseTwo.Manuscript.Forms.Comparison
