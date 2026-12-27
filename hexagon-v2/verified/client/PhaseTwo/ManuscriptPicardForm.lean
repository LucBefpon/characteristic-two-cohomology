import PhaseTwo.ManuscriptVolumeMatrix
import PhaseTwo.ManuscriptOrbitSmoothBounds
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Top multiderivations at a smooth point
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

structure At (p : R →ₐ[K] K) (J : (ι → R) → K) : Prop where
  add : ∀ x i a b, J (Function.update x i (a+b)) =
    J (Function.update x i a) + J (Function.update x i b)
  mul : ∀ x i a b, J (Function.update x i (a*b)) =
    p a * J (Function.update x i b) + p b * J (Function.update x i a)
  constant : ∀ x i (b : K), J (Function.update x i (algebraMap K R b)) = 0
  repeat' : ∀ x i j, i ≠ j → J (Function.update x i (x j)) = 0

namespace At

variable {J L : (ι → R) → K} {s t : ι → R}

def part (h : At p J) (x : ι → R) (i : ι) : tangentSpace p :=
  ⟨{ toFun := fun a => J (Function.update x i a)
     map_add' := h.add x i
     map_smul' := fun c a => by
       rw [Algebra.smul_def, h.mul, p.commutes, h.constant, mul_zero, add_zero]
       rfl }, h.mul x i⟩

def alternating (h : At p J) : AlternatingMap K R K ι where
  toFun := J
  map_update_add' := by
    intro di x i a b
    cases Subsingleton.elim di (Classical.typeDecidableEq ι)
    exact h.add x i a b
  map_update_smul' := by
    intro di x i c a
    cases Subsingleton.elim di (Classical.typeDecidableEq ι)
    exact map_smul (h.part x i).val c a
  map_eq_zero_of_eq' := by
    intro x i j he hn
    have hu := h.repeat' x i j hn
    rwa [← he, Function.update_eq_self] at hu

theorem combine (h : At p J) (g : At p L) (a b : K) :
    At p (fun t => a * J t - b * L t) := by
  constructor
  · intro x i r z
    rw [h.add, g.add]
    ring
  · intro x i r z
    rw [h.mul, g.mul]
    ring
  · intro x i c
    simp only [h.constant,g.constant,mul_zero,sub_zero]
  intro x i j e
  simp only [h.repeat' _ _ _ e,g.repeat' _ _ _ e,mul_zero,sub_zero]

variable [Fintype ι] [Module.Finite K (tangentSpace p)]

theorem detects (h : At p J) (hd : finrank K (tangentSpace p) = Fintype.card ι)
    (hs : J s ≠ 0) (v : tangentSpace p) (hv : ∀ i, v.val (s i) = 0) :
    ∀ r, v.val r = 0 := by
  let : Module.Free K (tangentSpace p) := Module.Free.of_divisionRing K (tangentSpace p)
  let u := fun i => test p (s i)
  have hu : ∀ i, ∃ f : Module.Dual K (Module.Dual K (tangentSpace p)),
      ∀ j, f (u j) = if i = j then 1 else 0 := by
    intro i
    refine ⟨(J s)⁻¹ • (Module.Dual.eval K _ (h.part s i)),fun j => ?_⟩
    change (J s)⁻¹ * J (Function.update s i (s j)) = _
    by_cases hij : i = j
    · subst j
      rw [Function.update_eq_self,inv_mul_cancel₀ hs,ite_eq_left rfl]
    rw [h.repeat' _ _ _ hij,mul_zero,ite_eq_right hij]
  have dd : finrank K (Module.Dual K (tangentSpace p)) = Fintype.card ι := by
    exact (@Subspace.dual_finrank_eq K (tangentSpace p) _ _ _).trans hd
  intro r
  exact (ManuscriptOrbit.Smooth.lower_aux u hu).2 dd (Module.Dual.eval K _ v) hv (test p r)

theorem vanish (h : At p J) (g : At p L)
    (hd : finrank K (tangentSpace p) = Fintype.card ι)
    (hs : J s ≠ 0) (hl : L s = 0) (t : ι → R) : L t = 0 := by
  suffices aux : ∀ (U : Finset ι) (x : ι → R), (∀ i ∉ U, ∃ j, x i = s j) → L x = 0 from
    aux Finset.univ t (by simp)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro x hx
    choose σ hσ using fun i => hx i (Finset.notMem_empty i)
    by_cases hi : Function.Injective σ
    · let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi)
      have he : x = s ∘ e := funext hσ
      rw [he]
      change g.alternating (s ∘ e) = 0
      rw [AlternatingMap.map_perm]
      change _ • L s = 0
      rw [hl,smul_zero]
    simp only [Function.Injective,not_forall] at hi
    obtain ⟨i,j,hij,hne⟩ := hi
    exact g.alternating.map_eq_zero_of_eq x (by rw [hσ i,hσ j,hij] : x i = x j) hne
  | @insert i U hi ih =>
    intro x hx
    have hz (j : ι) : (g.part x i).val (s j) = 0 := by
      apply ih
      intro a ha
      by_cases e : a = i
      · exact ⟨j,by rw [e,Function.update_self]⟩
      rw [Function.update_of_ne e]
      exact hx a (by simp [e,ha])
    have ht := h.detects hd hs (g.part x i) hz (x i)
    change L (Function.update x i (x i)) = 0 at ht
    rwa [Function.update_eq_self] at ht

theorem compare (h : At p J) (g : At p L)
    (hd : finrank K (tangentSpace p) = Fintype.card ι) (s t : ι → R) :
    J s * L t = L s * J t := by
  by_cases hs : J s = 0
  · by_cases ht : J t = 0
    · rw [hs,ht,mul_zero,zero_mul]
    have e := h.vanish (g.combine h (J t) (L t)) hd ht (by ring) s
    rw [hs,mul_zero,sub_zero] at e
    rw [hs,zero_mul,mul_comm,e]
  exact sub_eq_zero.mp (h.vanish (g.combine h (J s) (L s)) hd hs (by ring) t)

end At

end PhaseTwo.ManuscriptPicard
