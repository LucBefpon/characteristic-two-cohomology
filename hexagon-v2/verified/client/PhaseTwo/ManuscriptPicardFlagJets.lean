import PhaseTwo.ManuscriptPicardFlagCriterion

/-!
# Specializing geometric first-order points

The origin and slope give two coordinates over the test ring.
Consequently every geometric dual-number point is already defined
over a finitely generated subalgebra.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T S D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {j : H.Hom G} {i : N.Hom G} {p : ℕ}

namespace Incidence

open CharTwo.Symbol.Jets

def scalar (K : Type) [Field K] [Algebra K T] : T →ₐ[K] Trunc T 2 :=
  (cut K 2).comp CAlgHom

def jet (f : T →ₐ[K] R) : Trunc T 2 →ₐ[K] Trunc R 2 :=
  Ideal.Quotient.liftₐ _ ((cut K 2).comp (mapAlgHom f)) (by
    intro y hy
    obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp hy
    rw [hx,AlgHom.comp_apply,map_mul,map_pow]
    apply (cut_zero_iff (K := K)).mpr
    change X^2 ∣ (Polynomial.X.map f.toRingHom)^2 * _
    rw [map_X]
    exact dvd_mul_right _ _)

theorem jet_cut (f : T →ₐ[K] R) (x : T[X]) :
    jet f (cut K 2 x) = cut K 2 (x.map f.toRingHom) := rfl

theorem jet_scalar (f : T →ₐ[K] R) (x : T) :
    jet f (scalar K x) = scalar K (f x) := by
  change jet f (cut K 2 (C x)) = cut K 2 (C (f x))
  rw [jet_cut,map_C]
  rfl

theorem jet_value (f : T →ₐ[K] R) (x : Trunc T 2) :
    DualTest.origin K R (jet f x) = f (DualTest.origin K T x) := by
  obtain ⟨y,rfl⟩ := cut_surjective (K := K) 2 x
  rw [jet_cut,DualTest.origin_cut,DualTest.origin_cut,coeff_map]
  rfl

theorem jet_slope (f : T →ₐ[K] R) (x : Trunc T 2) :
    DualTest.slope K R (jet f x) = f (DualTest.slope K T x) := by
  obtain ⟨y,rfl⟩ := cut_surjective (K := K) 2 x
  rw [jet_cut,DualTest.slope_cut,DualTest.slope_cut,coeff_map]
  rfl

theorem jet_injective {f : T →ₐ[K] R} (hf : Function.Injective f) :
    Function.Injective (jet f) := by
  intro x y h
  apply dualTest_ext (K := K)
  · apply hf
    rw [← jet_value,← jet_value,h]
  apply hf
  rw [← jet_slope,← jet_slope,h]

theorem jet_mem (f : T →ₐ[K] R) (x : Trunc R 2)
    (hv : DualTest.origin K R x ∈ f.range) (hs : DualTest.slope K R x ∈ f.range) :
    x ∈ (jet f).range := by
  obtain ⟨v,hv⟩ := hv
  obtain ⟨s,hs⟩ := hs
  refine ⟨cut K 2 (C v + X*C s),dualTest_ext (K := K) ?_ ?_⟩
  · rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,jet_value,DualTest.origin_cut]
    simpa using hv
  rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,jet_slope,DualTest.slope_cut]
  simpa using hs

theorem lift_point {f : T →ₐ[K] R} (hf : Function.Injective f) (x : G.Point R)
    (hx : ∀ a, x.eval a ∈ f.range) : ∃ y : G.Point T, Point.extend f y = x := by
  let e := AlgEquiv.ofInjective f hf
  let g := x.eval.codRestrict _ hx
  refine ⟨⟨e.symm.toAlgHom.comp g⟩,Point.ext (AlgHom.ext fun a => ?_)⟩
  exact congrArg Subtype.val (e.apply_symm_apply (g a))

variable [Algebra L R] [IsScalarTower K L R]

theorem descend_point [Algebra.FiniteType K A] (x : G.Point (Trunc R 2)) :
    ∃ (U : Subalgebra L R) (_ : Algebra.FiniteType L U) (y : G.Point (Trunc U 2)),
      Point.extend (jet (U.val.restrictScalars K)) y = x := by
  obtain ⟨t,ht⟩ := Algebra.FiniteType.out (R := K) (A := A)
  let v := fun a => DualTest.origin K R (x.eval a)
  let s := fun a => DualTest.slope K R (x.eval a)
  let u := t.image v ∪ t.image s
  let U := Algebra.adjoin L (u : Set R)
  let f := U.val.restrictScalars K
  refine ⟨U,(Subalgebra.fg_iff_finiteType U).mp (Subalgebra.fg_adjoin_finset _),
    lift_point (f := jet f) (jet_injective (show Function.Injective f from Subtype.val_injective))
      x ?_⟩
  have he : Algebra.adjoin K (t : Set A) ≤ (jet f).range.comap x.eval := by
    apply Algebra.adjoin_le
    intro a ha
    apply jet_mem
    · exact ⟨⟨v a,Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))⟩,rfl⟩
    exact ⟨⟨s a,Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))⟩,rfl⟩
  rw [ht] at he
  exact fun a => he Algebra.mem_top

end Incidence

end PhaseTwo.ManuscriptPicard.Unipotent
