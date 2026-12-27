import CharTwo.VertexFRegular
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Descent from a single split principal open

A finitely generated algebra over an algebraically closed field has
finitely many generators over each Frobenius image. Thus an additive
Frobenius-linear operator on an open chart has a uniform denominator.
Iterating one splitting of the denominator removes its powers.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular
set_option autoImplicit false

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

section
variable [IsAlgClosed K] [Algebra K R] [CharP R 2]

def image (K R : Type) [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R] [CharP R 2]
    (e : ℕ) : Subalgebra K R where
  toSubsemiring := (iterateFrobenius R 2 e).range.toSubsemiring
  algebraMap_mem' x := by
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x (by positivity : 0 < (2:ℕ)^e)
    exact ⟨algebraMap K R y,by rw [iterateFrobenius_def,← map_pow,hy]⟩

theorem spanning (K R : Type) [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    [CharP R 2] [Algebra.FiniteType K R] (e : ℕ) :
    ∃ (n : ℕ) (u : Fin n → R), ∀ x : R, ∃ a : Fin n → R,
      ∑ i, a i^(2^e)*u i = x := by
  let A := image K R e
  let : Algebra.FiniteType A R := Algebra.FiniteType.of_restrictScalars_finiteType K A R
  let : Algebra.IsIntegral A R := by
    constructor
    intro x
    apply IsIntegral.of_pow (by positivity : 0 < (2:ℕ)^e)
    have h : x^(2^e) ∈ A := ⟨x,iterateFrobenius_def 2 e x⟩
    exact isIntegral_algebraMap (R := ↥A) (x := ⟨_,h⟩)
  let : Module.Finite A R := Algebra.IsIntegral.finite
  obtain ⟨n,u,hu⟩ := Module.Finite.exists_fin (R := ↥A) (M := R)
  refine ⟨n,u,fun x => ?_⟩
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (↥A) (v := u) (x := x)).mp
    (by rw [hu];trivial)
  have h (i : Fin n) : ∃ z : R, iterateFrobenius R 2 e z = (a i).val := (a i).property
  choose b hb using h
  refine ⟨b,Eq.trans ?_ ha⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [← iterateFrobenius_def,hb]
  rfl

end

variable {h : R} {e : ℕ} {f : S →+ S} {ι : R →+* S}

theorem common_power {n : ℕ} (hu : ∀ y : S, ∃ (m : ℕ) (x : R), y * ι h ^ m = ι x)
    (u : Fin n → S) : ∃ m : ℕ, ∀ i, ∃ x : R, u i * ι h ^ m = ι x := by
  choose k a ha using fun i => hu (u i)
  let m := Finset.univ.sup k
  refine ⟨m,fun i => ⟨a i * h^(m-k i),?_⟩⟩
  have hk : k i ≤ m := Finset.le_sup (f := k) (Finset.mem_univ _)
  rw [map_mul,map_pow,← ha,mul_assoc,← pow_add,Nat.add_sub_of_le hk]

theorem FLinear.clear (K : Type) [Field K] [IsAlgClosed K] [Algebra K R] [CharP R 2]
    [Algebra.FiniteType K R] (hf : FLinear e f)
    (hu : ∀ y : S, ∃ (m : ℕ) (x : R), y * ι h ^ m = ι x) :
    ∃ m : ℕ, ∀ x : R, ∃ y : R, f (ι x)*ι h^m = ι y := by
  obtain ⟨n,u,hs⟩ := spanning K R e
  obtain ⟨m,hm⟩ := common_power hu (fun i => f (ι (u i)))
  choose b hb using hm
  refine ⟨m,fun x => ?_⟩
  obtain ⟨a,ha⟩ := hs x
  refine ⟨∑ i, a i*b i,?_⟩
  rw [← ha,map_sum,map_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,hf,mul_assoc,hb,map_mul]

theorem FLinear.restrict (hf : FLinear e f) (hi : Function.Injective ι)
    {a : S} (hc : ∀ x : R, ∃ y : R, f (ι x)*a = ι y) :
    ∃ g : R →+ R, FLinear e g ∧ ∀ x, ι (g x) = f (ι x)*a := by
  choose g hg using hc
  have ha (x y : R) : g (x+y) = g x + g y := by
    apply hi
    rw [← hg,map_add,map_add,map_add,← hg,← hg,add_mul]
  refine ⟨AddMonoidHom.mk' g ha,fun x y => ?_,fun x => (hg x).symm⟩
  change g (x^(2^e)*y) = x*g y
  apply hi
  rw [← hg,map_mul,map_pow,hf,mul_assoc,map_mul,← hg]

theorem strong_chart (K : Type) [Field K] [IsAlgClosed K] [Algebra K R] [CharP R 2]
    [Algebra.FiniteType K R] (hs : Strong S) (hi : Function.Injective ι)
    (hu : ∀ y : S, ∃ (m : ℕ) (x : R), y * ι h ^ m = ι x) (hh : SplitAt h) :
    Strong R := by
  apply strong_of_powers hh
  intro c hc
  obtain ⟨e,f,hf,he⟩ := hs (ι c) (fun hz => hc (hi (hz.trans (map_zero _).symm)))
  obtain ⟨m,hm⟩ := hf.clear K hu
  obtain ⟨g,hg,ha⟩ := hf.restrict hi hm
  exact ⟨m,e,g,hg,hi (by rw [ha,he,one_mul,map_pow])⟩

theorem strong_away (K : Type) [Field K] [IsAlgClosed K] [Algebra K R] [CharP R 2]
    [Algebra.FiniteType K R] [Algebra R S] [IsLocalization.Away h S] [IsDomain R]
    (hs : Strong S) (hn : h ≠ 0) (hh : SplitAt h) : Strong R := by
  apply strong_chart K hs (ι := algebraMap R S) _ (IsLocalization.Away.surj h) hh
  apply IsLocalization.injective (M := Submonoid.powers h)
  rintro _ ⟨n,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hn)

end CharTwo.Vertex.FRegular
