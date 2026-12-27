import PhaseTwo.RepDLocalRange

/-!
# Clearing denominators simultaneously on both sides of an orbit map
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]

def clearedDomain (i : B →ₐ[K] A) (p : B) : Subalgebra K A where
  carrier := {x | ∃ (n : ℕ) (b : B), x * (i p)^n = i b}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨0,1,by simp⟩
  add_mem' := by
    rintro x y ⟨n,b,hb⟩ ⟨m,c,hc⟩
    refine ⟨n+m,b*p^m+c*p^n,?_⟩
    rw [pow_add,map_add,map_mul,map_mul,map_pow,map_pow,← hb,← hc]
    ring
  mul_mem' := by
    rintro x y ⟨n,b,hb⟩ ⟨m,c,hc⟩
    refine ⟨n+m,b*c,?_⟩
    rw [pow_add,map_mul,← hb,← hc,mul_mul_mul_comm]
  algebraMap_mem' k := ⟨0,algebraMap K B k,by simp⟩

variable {i : B →ₐ[K] A} {j : C →ₐ[K] A} {p s : B} {q t : C}

theorem joint_denominator [Algebra.FiniteType K C] (f : A →ₐ[K] K)
    (h : ∀ c, ∃ a b, f (i b) ≠ 0 ∧ j c * i b = i a) :
    ∃ p : B, f (i p) ≠ 0 ∧ ∀ c, j c ∈ clearedDomain i p := by
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := C)
  choose a b hb ha using h
  let p := ∏ c ∈ S, b c
  have hp : f (i p) ≠ 0 := by
    rw [show p = _ from rfl,map_prod,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun c _ => hb c
  have hm : Algebra.adjoin K (S : Set C) ≤ (clearedDomain i p).comap j := by
    apply Algebra.adjoin_le
    intro c hc
    obtain ⟨u,hu⟩ : b c ∣ p := Finset.dvd_prod_of_mem b hc
    change j c ∈ clearedDomain i p
    refine ⟨1,a c*u,?_⟩
    rw [pow_one,hu,map_mul,← mul_assoc,ha,map_mul]
  rw [hS] at hm
  exact ⟨p,hp,fun _ => hm trivial⟩

def CommonDenom (i : B →ₐ[K] A) (j : C →ₐ[K] A) (p : B) (q : C) (s : B) : Prop :=
  p ∣ s ∧ ∃ n : ℕ, i s = j q * (i p)^(n+1)

theorem common_denom (h : j q ∈ clearedDomain i p) : ∃ s, CommonDenom i j p q s := by
  obtain ⟨n,b,hb⟩ := h
  exact ⟨b*p,dvd_mul_left _ _,n,by rw [map_mul,← hb,pow_succ,mul_assoc]⟩

theorem CommonDenom.test (h : CommonDenom i j p q s) (f : A →ₐ[K] R) :
    IsUnit (f (i s)) ↔ IsUnit (f (i p * j q)) := by
  obtain ⟨_,n,h⟩ := h
  rw [h,map_mul,map_pow,map_mul,IsUnit.mul_iff,IsUnit.mul_iff]
  exact ⟨fun h => ⟨isUnit_of_dvd_unit (dvd_pow_self _ (Nat.succ_ne_zero _)) h.2,h.1⟩,
    fun h => ⟨h.2,h.1.pow _⟩⟩

theorem overlap_base (hi : ∀ c, j c ∈ clearedDomain i p)
    (hs : CommonDenom i j p q s) (f : A →ₐ[K] R) (hu : IsUnit ((f.comp i) s)) :
    let D := (awayLiftAlgHom (f.comp i) hu).range
    (∀ c, f (j c) ∈ D) ∧ adjoinsInv D (f (i p)) ∧ adjoinsInv D (f (j q)) := by
  let D := (awayLiftAlgHom (f.comp i) hu).range
  have h : adjoinsInv D (f (i s)) := away_inv_in hu
  obtain ⟨⟨b,hb⟩,n,he⟩ := hs
  have hp : adjoinsInv D (f (i p)) := by
    rw [hb,map_mul,map_mul] at h
    exact h.left (away_base_in hu b)
  refine ⟨fun c => ?_,hp,?_⟩
  · obtain ⟨m,a,ha⟩ := hi c
    apply (hp.pow m).cancel
    rw [← map_pow,← map_mul,ha]
    exact away_base_in hu a
  rw [he,map_mul,map_pow] at h
  exact h.left (D.pow_mem (away_base_in hu p) (n+1))

theorem overlap_le (hi : ∀ c, j c ∈ clearedDomain i p)
    (hs : CommonDenom i j p q s) (ht : CommonDenom j i q p t)
    (f : A →ₐ[K] R) (hu : IsUnit ((f.comp i) s)) (hv : IsUnit ((f.comp j) t)) :
    (awayLiftAlgHom (f.comp j) hv).range ≤ (awayLiftAlgHom (f.comp i) hu).range := by
  obtain ⟨hj,hp,hq⟩ := overlap_base hi hs f hu
  apply away_range_le hv hj
  obtain ⟨n,hn⟩ := ht.2
  rw [AlgHom.comp_apply,hn,map_mul,map_pow]
  exact hp.mul (hq.pow _)

end PhaseTwo.Rep
