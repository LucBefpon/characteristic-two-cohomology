import TargetBridgeVanishing

/-! The coordinate map onto global sections is an isomorphism for
every affine test. On any basic open it is the ordinary localization. -/
namespace TargetBridge.Fractions
open TopologicalSpace PrimeSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {W : Opens (PrimeSpectrum R)}
    (s : Sec (fun p => p) K W)

def denoms : Ideal R where
  carrier := {b | ∃ a : R, s * coord (fun p => p) K W b = coord (fun p => p) K W a}
  zero_mem' := ⟨0,by rw [map_zero,mul_zero]⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,mul_add,ha,hb,map_add]⟩
  smul_mem' := by
    rintro r x ⟨a,ha⟩
    refine ⟨a*r,?_⟩
    rw [smul_eq_mul,mul_comm r x,map_mul,←mul_assoc,ha,map_mul]

theorem denominator (hw : IsCompact (W : Set (PrimeSpectrum R))) (c : R)
    (i : basicOpen c ≤ W) :
    ∃ (n : ℕ) (a : R), s * coord (fun p => p) K W (c^n) = coord (fun p => p) K W a := by
  suffices c ∈ (denoms s).radical from this
  rw [←vanishingIdeal_zeroLocus_eq_radical,mem_vanishingIdeal]
  intro p hp
  by_contra m
  obtain ⟨d,hd,j,a,b,e⟩ := represent_basic s ⟨p,i m⟩
  let u := coord (fun p => p) K W
  have hz (q : W) (hq : q.val ∈ basicOpen d) : (s * u b - u a).val q = 0 :=
    sub_eq_zero.mpr (e ⟨q.val,hq⟩).2
  obtain ⟨n,hn⟩ := uniform_power _ d hw hz
  have he : b * d^n ∈ denoms s := by
    refine ⟨a * d^n, ?_⟩
    rw [sub_mul,sub_eq_zero] at hn
    change s * u (b*d^n) = u (a*d^n)
    rw [map_mul,←mul_assoc,hn,map_mul]
  have hd' : d^n ∉ p.asIdeal := by
    intro h
    exact hd (p.isPrime.mem_of_pow_mem _ h)
  exact p.isPrime.mul_notMem (e ⟨p,hd⟩).1 hd' ((mem_zeroLocus _ _).mp hp he)

variable (K R)

theorem globals : Function.Bijective (coord (R := R) (fun p => p) K ⊤) := by
  constructor
  · intro a b e
    have h (q : PrimeSpectrum R) (_ : q ∈ basicOpen (1 : R)) :
        algebraMap R (Localization.AtPrime q.asIdeal) (a-b) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg (value (fun p => p) K (U := ⊤) (x := q) trivial) e
    obtain ⟨n,hn⟩ := power_zero _ _ h
    rwa [one_pow,one_mul,sub_eq_zero] at hn
  · intro t
    obtain ⟨n,a,ha⟩ := denominator t isCompact_univ 1 le_top
    rw [one_pow,map_one,mul_one] at ha
    exact ⟨a,ha.symm⟩

theorem basic (c : R) : let W := basicOpen c
    letI := (coord (fun p => p) K W).toRingHom.toAlgebra
    IsLocalization.Away c (Sec (fun p => p) K W) := by
  intro W
  let u := coord (fun p => p) K W
  let := u.toRingHom.toAlgebra
  apply (isLocalization_iff (Submonoid.powers c) (Sec (fun p => p) K W)).mpr
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,n,rfl⟩
    change IsUnit (u (c^n))
    rw [map_pow]
    apply IsUnit.pow
    let t : ∀ q : W, Local (fun p => p) q.val := fun q =>
      IsLocalization.mk' _ 1 (⟨c,q.property⟩ : q.val.asIdeal.primeCompl)
    have he (q : W) : t q * inc (fun p => p) q.val c = inc (fun p => p) q.val 1 :=
      IsLocalization.mk'_spec _ 1 (⟨c,q.property⟩ : q.val.asIdeal.primeCompl)
    have ht : Regular (fun p => p) t :=
      fun x => ⟨W,x.property,le_rfl,1,c,fun q => ⟨q.property,he q⟩⟩
    apply IsUnit.of_mul_eq_one (⟨t,ht⟩ : Sec (fun p => p) K W)
    rw [mul_comm]
    exact Subtype.ext (funext fun q : W => (he q).trans (map_one _))
  · intro t
    obtain ⟨n,a,e⟩ := denominator t (isCompact_basicOpen _) c le_rfl
    exact ⟨⟨a,⟨c^n,n,rfl⟩⟩,e⟩
  · intro x y h
    have h' (q : PrimeSpectrum R) (m : q ∈ basicOpen c) :
        algebraMap R (Localization.AtPrime q.asIdeal) (x-y) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg (value (fun p => p) K (U := W) (x := q) m) h
    obtain ⟨n,hn⟩ := power_zero _ _ h'
    rw [mul_sub,sub_eq_zero] at hn
    exact ⟨⟨c^n,n,rfl⟩,hn⟩

#print axioms denominator
#print axioms globals
#print axioms basic

end
end TargetBridge.Fractions
