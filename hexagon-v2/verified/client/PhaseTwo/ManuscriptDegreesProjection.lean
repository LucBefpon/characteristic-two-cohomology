import CharTwo.CharacterSeries
import CharTwo.VertexCartanCharacter
import CharTwo.VertexCupFinite
import Mathlib.RingTheory.Ideal.Colon

/-! # Simultaneous projections by degree and torus weight -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

def part (q : ℤ) (a : F.P) : Submodule K B := G.untwistGrading.part q ⊓ d.weight (G.cupUntwist red.smooth).rep a

def project (q : ℤ) (a : F.P) : B →+ B :=
  ((d.split (G.cupUntwist red.smooth).rep).proj a).toAddMonoidHom.comp (G.untwistGrading.proj q)

theorem projected (q : ℤ) (a : F.P) (x : B) :
    project red d q a x ∈ part red d q a :=
  ⟨(d.split (G.cupUntwist red.smooth).rep).proj_mem (S := G.untwistGrading.part q) (fun g _ => untwistGrading_stable red.smooth q g)
    (G.untwistGrading.homogeneous q x) a, (d.split (G.cupUntwist red.smooth).rep).weight_proj _ _⟩

theorem fixed {q : ℤ} {a : F.P} {x : B} (hx : x ∈ part red d q a) :
    project red d q a x = x := by
  change (d.split (G.cupUntwist red.smooth).rep).proj a (G.untwistGrading.proj q x) = x
  rw [G.untwistGrading.fixed hx.1,(d.split (G.cupUntwist red.smooth).rep).proj_same hx.2]

theorem times {i : ℤ} {b : F.P} {x : B} (hx : x ∈ part red d i b)
    (q : ℤ) (a : F.P) (y : B) :
    project red d q a (x * y) = x * project red d (q-i) (a-b) y := by
  change (d.split (G.cupUntwist red.smooth).rep).proj a (G.untwistGrading.proj q (x*y)) = x * (d.split (G.cupUntwist red.smooth).rep).proj (a-b) (G.untwistGrading.proj (q-i) y)
  rw [G.untwistGrading.times hx.1]
  generalize G.untwistGrading.proj (q-i) y = z
  rw [← (d.split (G.cupUntwist red.smooth).rep).sum_proj z,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := d.weight_mul (G.cupUntwist red.smooth) hx.2 ((d.split (G.cupUntwist red.smooth).rep).weight_proj c z)
  by_cases he : a-b = c
  · rw [he,(d.split (G.cupUntwist red.smooth).rep).proj_same ((d.split (G.cupUntwist red.smooth).rep).weight_proj _ _)]
    exact (d.split (G.cupUntwist red.smooth).rep).proj_same (by rwa [show b+c=a from by rw [← he]; abel] at h)
  rw [(d.split (G.cupUntwist red.smooth).rep).proj_other he ((d.split (G.cupUntwist red.smooth).rep).weight_proj _ _),
    (d.split (G.cupUntwist red.smooth).rep).proj_other (show a ≠ b+c from fun h' => he (by rw [h'];abel)) h,mul_zero]

theorem zero_below {q : ℤ} (hq : q < 0) (a : F.P) : part red d q a = ⊥ :=
  eq_bot_iff.mpr fun _ h => (Submodule.mem_bot _).mpr (G.untwistGrading.positive hq h.1)

theorem nat_part (q : ℕ) (a : F.P) :
    part red d q a = d.barWeightSpace red q a := by
  rw [part, untwistGrading_nat,barWeightSpace,schemeWeight_eq]

theorem finite_part (q : ℤ) (a : F.P) : Module.Finite K (part red d q a) := by
  by_cases h : q < 0
  · rw [zero_below red d h]
    infer_instance
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
  let := cup_untwist_finite G j
  rw [nat_part]
  exact Submodule.finiteDimensional_of_le
    (show d.barWeightSpace red j a ≤ Untwist.sub (G.Hq j) from inf_le_left)

def Stable (I : Ideal B) : Prop :=
  ∀ x ∈ I, ∀ (q : ℤ) (a : F.P), project red d q a x ∈ I

abbrev over {R : Type} [CommRing R] (I : Ideal R) (x : R) := I ⊔ Ideal.span {x}
abbrev under {R : Type} [CommRing R] (I : Ideal R) (x : R) := I.colon {x}

theorem mem_under {R : Type} [CommRing R] {I : Ideal R} {x y : R} :
    y ∈ under I x ↔ x * y ∈ I := by
  rw [under, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

variable {x : Untwist K G.H} {I : Ideal (Untwist K G.H)}

theorem Stable.under_ideal {i : ℤ} {b : F.P} (h : Stable red d I) (hx : x ∈ part red d i b) :
    Stable red d (under I x) := by
  intro y hy q a
  have hm := h _ (mem_under.mp hy) (q+i) (a+b)
  rwa [times red d hx,add_sub_cancel_right,add_sub_cancel_right,← mem_under] at hm

theorem Stable.over_ideal {i : ℤ} {b : F.P} (h : Stable red d I) (hx : x ∈ part red d i b) :
    Stable red d (over I x) := by
  intro y hy q a
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hw
  rw [map_add,times red d hx]
  exact Submodule.mem_sup.mpr ⟨_,h _ hz _ _,_,Ideal.mem_span_singleton.mpr ⟨_,rfl⟩,rfl⟩


end Rational

end
end PhaseTwo.ManuscriptDegrees
