import PhaseTwo.ManuscriptOrbitTranslationDiagram
import PhaseTwo.OrbitFieldChainImage

/-!
# Extending the central translations to all test points

Inside a normalized orbit ring the lower normalization and the ambient
functions generate the ring by the dual-family identity. Thus the
ambient action has a unique lift over the lower normalization.
The same reasoning applies to the unnormalized ring and its fixed algebra.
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


variable {j : D.Hom Y} {L : Subalgebra K A} {φ : A →ₐ[K] L} {f : C →ₐ[K] L}

namespace Diagram
variable (h : Diagram j z L φ f)
include h

theorem lift (i : R →ₐ[K] B ⊗[K] A) (hi : Function.Injective i)
    (v : Y.Point R) (r : L →ₐ[K] R)
    (hv : Point.extend i v = Point.extend includeLeft z * value Y φ (includeRight.comp L.val))
    (hr : ∀ a : L, i (r a) = 1 ⊗ₜ[K] a.val) :
    ∃ q : L →ₐ[K] R, value Y φ q = v ∧ q.comp f = r.comp f := by
  let g := (co j).comp L.val
  have hg (a : A) : g (φ a) = i (v.eval a) :=
    DFunLike.congr_fun (congrArg Point.eval (h.coaction.trans hv.symm)) a
  have he (c : C) : g (f c) = i (r (f c)) :=
    (fixed_iff_co.mp (h.fixed c)).trans (hr _).symm
  have hf (a : L) : g a ∈ i.range := by
    obtain ⟨I,fi,u,b,hd⟩ := h.dual
    rw [← hd a,map_sum]
    apply Subalgebra.sum_mem
    intro l _
    rw [map_mul,he,hg]
    exact ⟨_,map_mul i _ _⟩
  let e := AlgEquiv.ofInjective i hi
  let q := e.symm.toAlgHom.comp (g.codRestrict i.range hf)
  have hq (a : L) : i (q a) = g a :=
    congrArg Subtype.val (e.apply_symm_apply ⟨g a,hf a⟩)
  exact ⟨q,Point.ext (AlgHom.ext fun a => hi ((hq (φ a)).trans (hg a))),
    AlgHom.ext fun c => hi ((hq (f c)).trans (he c))⟩

theorem universal :
    ∃ q : L →ₐ[K] z.eval.range ⊗[K] L,
      value Y φ q = Point.extend includeLeft (⟨z.eval.rangeRestrict⟩ : Y.Point z.eval.range) *
        value Y φ includeRight ∧ q.comp f = includeRight.comp f := by
  let i := Algebra.TensorProduct.map z.eval.range.val L.val
  have hi : Function.Injective i :=
    OrbitFieldChain.tensor_injective Subtype.val_injective Subtype.val_injective
  have hr (a : L) : i (includeRight a) = 1 ⊗ₜ[K] a.val := rfl
  apply h.lift i hi _ _ _ hr
  rw [map_mul]
  rfl

theorem translate (x : L →ₐ[K] R) (t : Y.Point R)
    (ht : ∀ a, z.eval a = 0 → t.eval a = 0) :
    ∃! y : L →ₐ[K] R, value Y φ y = t * value Y φ x ∧ y.comp f = x.comp f := by
  obtain ⟨e,he⟩ := factors ht
  obtain ⟨q,hq,hf⟩ := h.universal
  let p := productMap e x
  have hp (a : L) : p (includeRight a) = x a := by
    change productMap e x ((1 : z.eval.range) ⊗ₜ[K] a) = _
    rw [productMap_apply_tmul,map_one,one_mul]
  have hv : Point.extend p (value Y φ includeRight) = value Y φ x :=
    Point.ext (AlgHom.ext fun a => hp (φ a))
  have ht' : Point.extend p (Point.extend includeLeft (⟨z.eval.rangeRestrict⟩ :
      Y.Point z.eval.range)) = t := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change productMap e x (z.eval.rangeRestrict a ⊗ₜ[K] (1 : L)) = t.eval a
    rw [productMap_apply_tmul,map_one,mul_one]
    exact DFunLike.congr_fun he a
  have hu : value Y φ (p.comp q) = t * value Y φ x := by
    change Point.extend p (value Y φ q) = _
    rw [hq,map_mul,hv,ht']
  have hg : (p.comp q).comp f = x.comp f := by
    rw [AlgHom.comp_assoc,hf]
    exact AlgHom.ext fun c => hp (f c)
  exact ⟨_,⟨hu,hg⟩,fun _ h' => h.equal (h'.2.trans hg.symm) (h'.1.trans hu.symm)⟩

theorem transit (x y : L →ₐ[K] R) (hxy : y.comp f = x.comp f) :
    ∃! t : Y.Point R, (∀ a, z.eval a = 0 → t.eval a = 0) ∧
      value Y φ y = t * value Y φ x :=
  ⟨_,⟨h.difference hxy,(inv_mul_cancel_right _ _).symm⟩,fun _ ht =>
    (mul_inv_eq_iff_eq_mul.mpr ht.2).symm⟩

end Diagram
end PhaseTwo.ManuscriptOrbit.Translation
