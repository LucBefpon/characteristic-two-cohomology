import PhaseTwo.ManuscriptPicardIncidence
import PhaseTwo.ParityModules
import CharTwo.VertexMatrixConeTangent

/-!
# Testing an infinitesimal failure of uniqueness of the Springer flag

A nonzero finitely generated nil ideal has a nonzero simple quotient
as a module. Over a geometric point the quotient gives a first-order
functional. This remains true for test rings that are not Noetherian.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Incidence

open CharTwo CharTwo.AffineGroup CharTwo.Symbol.Jets

variable {K T S L A B : Type} [Field K] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} {j : H.Hom G} {J : Ideal T}

structure Probe (K : Type) [Field K] [Algebra K T] (J : Ideal T)
    (L : Type) [Field L] [Algebra K L] where
  q : T →ₐ[K] L
  slope : T →ₗ[K] L
  nil : ∀ x ∈ J, q x = 0
  linear : ∀ x : T, ∀ y ∈ J, slope (x*y) = q x * slope y

omit [Algebra K T] in
theorem residue (hf : J.FG) (hn : J ≠ ⊥) :
    ∃ (P : Ideal T) (_ : P.IsMaximal) (l : J →ₗ[T] T ⧸ P), Function.Surjective l := by
  let := Module.Finite.iff_fg.mpr hf
  let := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨N,hN,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule T J)).resolve_left bot_ne_top
  let Q := J ⧸ N
  let : IsSimpleModule T Q := isSimpleModule_iff_isCoatom.mpr hN
  let := IsSimpleModule.nontrivial T Q
  obtain ⟨y,hy⟩ := exists_ne (0 : Q)
  let f := LinearMap.toSpanSingleton T Q y
  let P : Ideal T := f.ker
  let e := f.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective T hy)
  exact ⟨P,IsSimpleModule.ker_toSpanSingleton_isMaximal T hy,e.symm.toLinearMap.comp N.mkQ,
    e.symm.surjective.comp N.mkQ_surjective⟩

theorem exists_probe (K : Type) [Field K] [Algebra K T] (hf : J.FG)
    (hn : J ≠ ⊥) (hnil : ∀ x ∈ J, IsNilpotent x) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L)
      (w : Probe K J L), ∃ x ∈ J, w.slope x ≠ 0 := by
  obtain ⟨P,hP,l,hl⟩ := residue hf hn
  let := Ideal.Quotient.field P
  let E := T ⧸ P
  let L := AlgebraicClosure E
  let : Algebra K L := Algebra.compHom L (algebraMap K E)
  let u : E →ₐ[K] L := { __ := algebraMap E L, commutes' _ := rfl }
  let q := u.comp (Ideal.Quotient.mkₐ K P)
  let U := J.restrictScalars K
  obtain ⟨g,hg⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let s : T →ₗ[K] L := u.toLinearMap.comp ((l.restrictScalars K).comp g)
  have hs (x : J) : s x.val = u (l x) := by
    have he : g x.val = x := DFunLike.congr_fun hg x
    change u (l (g x.val)) = _
    rw [he]
  have hm (x : T) (y : T) (hy : y ∈ J) : s (x*y) = q x * s y := by
    let z : J := ⟨y,hy⟩
    change s (x • z).val = q x * s z.val
    rw [hs,hs,map_smul]
    change u (Ideal.Quotient.mk P x * l z) = _
    rw [map_mul]
    rfl
  obtain ⟨x,hx⟩ := hl 1
  refine ⟨L,_,_,inferInstance,⟨q,s,fun y hy => ((hnil y hy).map q).eq_zero,hm⟩,x.val,
    x.property,?_⟩
  change s x.val ≠ 0
  rw [hs,hx,map_one]
  exact one_ne_zero

theorem Probe.detect {I : Ideal A} {f : A →ₐ[K] T} (w : Probe K (I.map f.toRingHom) L)
    (h : ∀ a ∈ I, w.slope (f a) = 0) : ∀ x ∈ I.map f.toRingHom, w.slope x = 0 := by
  intro x hx
  change x ∈ Submodule.span T _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    exact h a ha
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | smul c x hx ih => rw [smul_eq_mul,w.linear c x hx,ih,mul_zero]

end Incidence

end PhaseTwo.ManuscriptPicard.Unipotent
