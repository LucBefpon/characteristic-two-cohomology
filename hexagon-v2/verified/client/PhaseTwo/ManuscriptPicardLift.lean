import PhaseTwo.ManuscriptPicardKernel

/-!
# Lifting unipotent elements through a finite central covering

A p-power map is a permutation on geometric points of the finite kernel.
Adjusting a lift by the unique central root gives a unipotent lift.
On nonreduced algebras, differences belong to the connected kernel.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

variable [Fact p.Prime] [CharP K p]

theorem Power.character {g : G.Point L} (hg : Power p g) (χ : G.Point L →* Lˣ) :
    χ g = 1 := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨n,hn⟩ := hg
  apply Units.ext
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  refine ⟨p^n,?_⟩
  rw [Units.val_one,difference_power (K := K) (D := L) (χ g).val n,
    ← Units.val_pow_eq_pow_val,← map_pow,hn,map_one,Units.val_one,sub_self]

theorem Diagonal.trivial (hd : Diagonal G) {x : G.Point K} (hx : Power p x) : x = 1 := by
  obtain ⟨s,hs,hspan⟩ := hd
  apply Point.ext
  apply AlgHom.ext
  intro a
  have ha : a ∈ Submodule.span K (s : Set A) := by rw [hspan]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    have hh := hs a ha
    rw [hh.eval_one]
    exact congrArg Units.val (hx.character (hh.character K))
  | zero => rw [map_zero,map_zero]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul t a _ ha => rw [map_smul,map_smul,ha]

omit [Fact p.Prime] [CharP K p] in
theorem Power.left_mul {x y : G.Point T} (hx : Power p x) (hy : Power p y)
    (h : Commute x y) : Power p (x*y⁻¹) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m+n,?_⟩
  rw [h.inv_right.mul_pow,inv_pow,pow_add,pow_mul,hm,one_pow,mul_comm (p^m),
    pow_mul,hn,one_pow,inv_one,one_mul]

namespace Cover

variable (h : Cover π) [IsAlgClosed L]
include h

theorem trivial {z : H.Point L} (hk : π.point z = 1) (hz : Power p z) : z = 1 := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hmem : z ∈ ((kernel π).incl.point (R := L)).range := by
    rw [DerivedCover.SchemeKernel.range]
    exact hk
  obtain ⟨w,rfl⟩ := hmem
  obtain ⟨n,hn⟩ := hz
  have hw : w^(p^n : ℕ) = 1 := (kernel π).immersion.injective
    (by rw [map_pow,map_one]; exact hn)
  let e := (kernel π).scheme.restrictPoint L L
  have he : Power p (e.symm w) := ⟨n,by rw [← map_pow,hw,map_one]⟩
  have hw1 : w = 1 := e.symm.injective (((h.diagonal L).trivial he).trans (map_one _).symm)
  rw [hw1,map_one]

theorem unique {x y : H.Point L} (hx : Power p x) (hy : Power p y)
    (he : π.point x = π.point y) : x = y := by
  have hk : π.point (x*y⁻¹) = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
  have hc := Subgroup.mem_center_iff.mp (h.central L _ hk) y
  have hxy : Commute x y := by
    apply Eq.symm
    apply mul_right_cancel (b := y⁻¹)
    simpa only [mul_assoc,inv_mul_cancel,mul_inv_cancel,mul_one] using hc
  exact mul_inv_eq_one.mp (h.trivial hk (hx.left_mul hy hxy))

theorem lift {x : G.Point L} (hx : Power p x) :
    ∃ y : H.Point L, Power p y ∧ π.point y = x := by
  have hu : Power p ((G.restrictPoint L L).symm x) := by
    obtain ⟨n,hn⟩ := hx
    exact ⟨n,by rw [← map_pow,hn,map_one]⟩
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨y,hy⟩ := h.image L x (fun χ => hu.character (χ.hom L))
  obtain ⟨n,hn⟩ := hx
  let D := (π.point (R := L)).ker
  let := h.kernel_finite L
  let t : D → D := fun z => z^(p^n : ℕ)
  have ht : Function.Injective t := by
    intro z z' he
    have hq : z.val^(p^n : ℕ) = z'.val^(p^n : ℕ) := congrArg Subtype.val he
    have hc : Commute z.val z'.val := Subgroup.mem_center_iff.mp (h.central L _ z'.property) _
    apply Subtype.ext
    apply mul_inv_eq_one.mp
    apply h.trivial (p := p)
    · rw [map_mul,map_inv,show π.point z.val = 1 from z.property,
        show π.point z'.val = 1 from z'.property,inv_one,one_mul]
    exact ⟨n,by rw [hc.inv_right.mul_pow,inv_pow,hq,mul_inv_cancel]⟩
  have hD : y^(p^n : ℕ) ∈ D := by
    change π.point _ = 1
    rw [map_pow,hy,hn]
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective ht ⟨_,hD⟩
  have hz' : z.val^(p^n : ℕ) = y^(p^n : ℕ) := congrArg Subtype.val hz
  have hc : Commute y z.val := Subgroup.mem_center_iff.mp (h.central L _ z.property) _
  exact ⟨y*z.val⁻¹,⟨n,by rw [hc.inv_right.mul_pow,inv_pow,hz',mul_inv_cancel]⟩,
    by rw [map_mul,map_inv,show π.point z.val = 1 from z.property,inv_one,mul_one,hy]⟩

theorem pull_finite (p : ℕ) : (pull p π).toRingHom.Finite := by
  apply RingHom.Finite.of_comp_finite (f := (restrict p G).toRingHom)
  exact (RingHom.Finite.of_surjective (restrict p H).toRingHom
    (Ideal.Quotient.mkₐ_surjective _ _)).comp h.finite

theorem pull_injective (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Injective (pull p π) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) a
  have hb : π.pull b ∈ ideal p H := Ideal.Quotient.eq_zero_iff_mem.mp ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro E _ _ x hx
  let M := AlgebraicClosure E
  let i := IsScalarTower.toAlgHom K E M
  obtain ⟨y,hy,he⟩ := h.lift (hx.extend i)
  apply i.injective
  change (Point.extend i x).eval b = i 0
  rw [← he,map_zero]
  exact hb M y hy

theorem difference {x y : H.Point T} (hx : Power p x) (hy : Power p y)
    (he : π.point x = π.point y) :
    x*y⁻¹ ∈ ((inclusion π h.finite).point (R := T)).range := by
  rw [inclusion_range]
  refine ⟨by rw [map_mul,map_inv,he,mul_inv_cancel],?_⟩
  intro E _ _ _ i
  rw [map_mul,map_inv,mul_inv_eq_one]
  exact h.unique (hx.extend i) (hy.extend i) (congrArg (Point.extend i) he)

end Cover
end PhaseTwo.ManuscriptPicard.Unipotent
