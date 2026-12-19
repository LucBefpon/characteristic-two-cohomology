import CharTwo.Finite
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Finite normalization over a normal affine base, including inseparable fields

The trace argument handles the separable part. On a finite extension
a single Frobenius power then lands in that part. Restricting scalars
along the finite Frobenius map makes the power map linear.
-/
namespace CharTwo.Normalization
noncomputable section
set_option autoImplicit false
variable {R S T L : Type} [CommRing R] [CommRing S] [CommRing T]
  [Field L]

theorem finite_of_injection [IsNoetherianRing R] {f : R →+* S} {g : S →+* T}
    (h : (g.comp f).Finite) (hg : Function.Injective g) : f.Finite := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  let : Module.Finite R T := h
  let := isNoetherian_of_isNoetherianRing_of_finite R T
  let u : S →ₗ[R] T := {
    toFun := g
    map_add' := map_add g
    map_smul' c x := map_mul g (f c) x }
  exact Module.Finite.of_injective u hg

theorem finite_power (K : Type) [Field K] [IsAlgClosed K] [Algebra K R]
    [Algebra.FiniteType K R] [CharP R 2] (n : ℕ) : (iterateFrobenius R 2 n).Finite := by
  let f := iterateFrobenius R 2 n
  have hp : 0 < 2^n := pow_pos (by decide) _
  let B : Subalgebra K R := {
    f.range with
    algebraMap_mem' c := by
      obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp
      exact ⟨algebraMap K R a,(map_pow (algebraMap K R) a _).symm⟩ }
  let e : R →+* B := f.codRestrict B (fun x => ⟨x,rfl⟩)
  have hs : Function.Surjective e := by
    rintro ⟨z,w,hw⟩
    exact ⟨w,Subtype.ext hw⟩
  have hm : Module.Finite B R := by
    let : Algebra.FiniteType B R := Algebra.FiniteType.of_restrictScalars_finiteType K B R
    have hI : Algebra.IsIntegral B R := by
      constructor
      intro x
      exact IsIntegral.of_pow hp (isIntegral_algebraMap (R := ↥B) (x := ⟨f x,x,rfl⟩))
    exact Algebra.IsIntegral.finite
  exact (RingHom.finite_algebraMap.mpr hm).comp (RingHom.Finite.of_surjective e hs)

section
variable {F : Type} [Field F] [Algebra F L] [FiniteDimensional F L] [CharP F 2]

theorem uniform_power (E : IntermediateField F L) [IsPurelyInseparable E L] :
    ∃ n : ℕ, ∀ x : L, x ^ (2^n) ∈ E := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap F E) 2 (by decide)
  let := CharP.of_ringHom_of_ne_zero (algebraMap F L) 2 (by decide)
  let v := Module.finBasis F L
  choose e he using (fun i => IsPurelyInseparable.pow_mem E 2 (v i))
  let n := Finset.univ.sup e
  have h (i) : (v i) ^ (2^n) ∈ E := by
    obtain ⟨a,ha⟩ := he i
    have hi : e i ≤ n := Finset.le_sup (f := e) (Finset.mem_univ i)
    rw [← Nat.add_sub_of_le hi,pow_add,pow_mul,← ha]
    exact pow_mem a.property (2^(n-e i) : ℕ)
  refine ⟨n,fun x => ?_⟩
  change (iterateFrobenius L 2 n) x ∈ E
  rw [← v.sum_repr x,map_sum]
  apply E.sum_mem
  intro i _
  rw [Algebra.smul_def,map_mul]
  rw [iterateFrobenius_def,iterateFrobenius_def]
  exact E.mul_mem (pow_mem (E.algebraMap_mem _) (2^n : ℕ)) (h i)

end

section
variable (K F : Type) [Field K] [Field F] [IsAlgClosed K]
  [Algebra K R] [Algebra.FiniteType K R] [IsDomain R] [IsIntegrallyClosed R] [CharP R 2]
  [Algebra R F] [IsFractionRing R F] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
  [FiniteDimensional F L]

include K in
theorem finite_of_powers (E : IntermediateField F L) [Algebra.IsSeparable F E]
    (n : ℕ) (h : ∀ x : L, x ^ (2^n) ∈ E) :
    Module.Finite R (integralClosure R L) := by
  let := Algebra.FiniteType.isNoetherianRing K R
  let := CharP.of_ringHom_of_ne_zero (algebraMap R L) 2 (by decide)
  let : IsScalarTower R E L := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [IsScalarTower.algebraMap_apply R F L,IsScalarTower.algebraMap_apply R F E,
      IsScalarTower.algebraMap_apply F E L])
  let B := integralClosure R E
  let C := integralClosure R L
  have hf : Module.Finite R B := IsIntegralClosure.finite R F E B
  let g : L →+* E := (iterateFrobenius L 2 n).codRestrict E h
  have hg (x : L) : algebraMap E L (g x) = x ^ (2^n) := rfl
  let k : C →+* B := g.restrict C B (fun x hx => by
    apply IsIntegral.tower_bot (algebraMap E L).injective
    rw [hg]
    exact (show IsIntegral R x from hx).pow _)
  have hi : Function.Injective k := by
    intro x y he
    apply Subtype.ext
    apply iterateFrobenius_inj L 2 n
    exact congrArg (fun b : B => algebraMap E L b.val) he
  have hc : k.comp (algebraMap R C) = (algebraMap R B).comp (iterateFrobenius R 2 n) := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    apply (algebraMap E L).injective
    change algebraMap E L (g (algebraMap R L r)) =
      algebraMap E L (algebraMap R E (iterateFrobenius R 2 n r))
    rw [← IsScalarTower.algebraMap_apply,hg,iterateFrobenius_def,map_pow]
  apply RingHom.finite_algebraMap.mp
  apply finite_of_injection (g := k) _ hi
  rw [hc]
  exact (RingHom.finite_algebraMap.mpr hf).comp (finite_power K n)

include K F in
theorem finite_closure : Module.Finite R (integralClosure R L) := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap R F) 2 (by decide)
  obtain ⟨n,hn⟩ := uniform_power (separableClosure F L)
  exact finite_of_powers K F (separableClosure F L) n hn

end
end
end CharTwo.Normalization
