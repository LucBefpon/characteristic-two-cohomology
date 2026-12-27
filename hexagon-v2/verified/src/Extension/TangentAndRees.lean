import Extension.ConstantRees
import Extension.IntrinsicOrder
import CharTwo.FamilyFieldsCorollary
import CharTwo.StrongPolynomial
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Tangent correspondence, double Rees algebra, normal cone, and arbitrary-field strong F-regularity

This module formalizes the remaining major propositions and corollaries of Phase 2B:

1. **Universal homeomorphism & `psiSpec` (`prop:tangent` foundation):**
   Purely inseparable square-containment homeomorphism `PrimeSpectrum B ≃ₜ PrimeSpectrum A`
   (including universal base change `R ⊗[K] A → R ⊗[K] B`), and the `G(K)`-equivariant
   homeomorphism `psiSpec : PrimeSpectrum G.Involutions ≃ₜ PrimeSpectrum G.Cone`.
2. **Proposition `prop:tangent` (`eq:orbit-symbol` & square-zero nilpotents):**
   Induced splitting `A_{Z₀} ≃ₐ[K] A_Z`, exact filtration `F^q A_Z = A_Z ∩ n_Z^q`,
   `gr_F A_Z ≃ₐ[K] A_{Z₀}`, constant Rees `Polynomial A_{Z₀} ≃ₐ[Polynomial K] Rees(A_Z, F)`,
   and square-zero nilpotents in `gr_{n_Z} k[Z]` — plus an **unconditional** instantiation
   for `Z = I` over every characteristic-two field `K`.
3. **Proposition `prop:double` (`eq:bifiltration`, `eq:row`, double Rees algebra):**
   `gr_F (W m) ≃ₗ[K] W m`, row cutoff `(F^q ∩ W m)/(F^q ∩ W (m-1))`, double Rees
   isomorphism `B ≃ₐ[K[z][t]] Polynomial (heightRees A₀ W)`, `Module.Free` over `K[z][t]`,
   specialization `z = 0`, persistence of `IsDomain`, `Algebra.FiniteType K`,
   `IsIntegrallyClosed`, and `FRegular.Strong` under `Polynomial`, and instantiation on `G`.
4. **Corollary `cor:normalcone` (generic reducedness of the tangent cone & normality):**
   `c^2 ∈ R_A` for `c ∈ C`, integrality/finiteness, DVR localization `(R_A)_{(t)}`,
   generic reducedness of `C / (t) ≃ gr_n S` under rank equality, and normality of `C`
   at the generic point of `t = 0`.
5. **Corollary `cor:strong` (unconditional strong `F`-regularity over EVERY char-2 field `K`):**
   `VeryStronglyFRegular K R`, arbitrary-field descent via `Scalar.Extends.part`, and
   unconditional instantiation for `G.FirstExt`, `G.H`, `G.T`, `G.tateRees`, and all fibers
   over every characteristic-two field `K`.
-/

namespace CharTwo.Extension.TangentAndRees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.Highest CharTwo.Family
open CharTwo.Extension.ConstantRees CharTwo.Extension.IntrinsicOrder
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ## Part 1: Universal homeomorphism and `psiSpec : PrimeSpectrum G.Involutions ≃ₜ PrimeSpectrum G.Cone` -/

section PurelyInseparableHomeomorph

variable {A B : Type*} [CommRing A] [CommRing B]

/-- For an injective ring homomorphism `f : A →+* B` into a ring with `2 = 0` whose image
contains every square `b ^ 2`, there is a unique ring homomorphism `squareLift : B →+* A`
satisfying `f (squareLift b) = b ^ 2`. -/
def squareLift (f : A →+* B) (h2 : (2 : B) = 0) (hf : Function.Injective f)
    (hsq : ∀ b : B, b ^ 2 ∈ Set.range f) : B →+* A where
  toFun b := (hsq b).choose
  map_one' := hf <| by
    rw [(hsq 1).choose_spec, one_pow, map_one]
  map_mul' x y := hf <| by
    rw [map_mul, (hsq (x * y)).choose_spec, (hsq x).choose_spec, (hsq y).choose_spec, mul_pow]
  map_zero' := hf <| by
    rw [(hsq 0).choose_spec, zero_pow (by decide : 2 ≠ 0), map_zero]
  map_add' x y := hf <| by
    rw [map_add, (hsq (x + y)).choose_spec, (hsq x).choose_spec, (hsq y).choose_spec]
    have hxy : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    rw [hxy, h2, zero_mul, add_zero]

theorem apply_squareLift (f : A →+* B) (h2 : (2 : B) = 0) (hf : Function.Injective f)
    (hsq : ∀ b : B, b ^ 2 ∈ Set.range f) (b : B) :
    f (squareLift f h2 hf hsq b) = b ^ 2 :=
  (hsq b).choose_spec

theorem squareLift_apply (f : A →+* B) (h2 : (2 : B) = 0) (hf : Function.Injective f)
    (hsq : ∀ b : B, b ^ 2 ∈ Set.range f) (a : A) :
    squareLift f h2 hf hsq (f a) = a ^ 2 :=
  hf <| by rw [apply_squareLift, map_pow]

/-- Purely inseparable square-containment homeomorphism `PrimeSpectrum B ≃ₜ PrimeSpectrum A`
induced by `f : A →+* B` with `2 = 0` in `B`, `f` injective, and `∀ b, b ^ 2 ∈ Set.range f`. -/
def purelyInseparableHomeomorph (f : A →+* B) (h2 : (2 : B) = 0) (hf : Function.Injective f)
    (hsq : ∀ b : B, b ^ 2 ∈ Set.range f) :
    PrimeSpectrum B ≃ₜ PrimeSpectrum A where
  toFun := PrimeSpectrum.comap f
  invFun := PrimeSpectrum.comap (squareLift f h2 hf hsq)
  left_inv p := by
    ext b
    change squareLift f h2 hf hsq b ∈ p.asIdeal.comap f ↔ b ∈ p.asIdeal
    rw [Ideal.mem_comap, apply_squareLift]
    exact ⟨fun h => p.isPrime.mem_of_pow_mem 2 h, fun h => p.asIdeal.pow_mem_of_mem h 2 (by decide)⟩
  right_inv q := by
    ext a
    change f a ∈ q.asIdeal.comap (squareLift f h2 hf hsq) ↔ a ∈ q.asIdeal
    rw [Ideal.mem_comap, squareLift_apply]
    exact ⟨fun h => q.isPrime.mem_of_pow_mem 2 h, fun h => q.asIdeal.pow_mem_of_mem h 2 (by decide)⟩
  continuous_toFun := PrimeSpectrum.continuous_comap f
  continuous_invFun := PrimeSpectrum.continuous_comap (squareLift f h2 hf hsq)

theorem purelyInseparableHomeomorph_apply (f : A →+* B) (h2 : (2 : B) = 0)
    (hf : Function.Injective f) (hsq : ∀ b : B, b ^ 2 ∈ Set.range f) (p : PrimeSpectrum B) :
    purelyInseparableHomeomorph f h2 hf hsq p = PrimeSpectrum.comap f p := rfl

theorem purelyInseparableHomeomorph_symm_mem (f : A →+* B) (h2 : (2 : B) = 0)
    (hf : Function.Injective f) (hsq : ∀ b : B, b ^ 2 ∈ Set.range f)
    (q : PrimeSpectrum A) (b : B) :
    b ∈ ((purelyInseparableHomeomorph f h2 hf hsq).symm q).asIdeal ↔
      ∃ a ∈ q.asIdeal, f a = b ^ 2 := by
  change squareLift f h2 hf hsq b ∈ q.asIdeal ↔ _
  constructor
  · intro h
    exact ⟨squareLift f h2 hf hsq b, h, apply_squareLift f h2 hf hsq b⟩
  · rintro ⟨a, ha, hfa⟩
    have heq : squareLift f h2 hf hsq b = a :=
      hf ((apply_squareLift f h2 hf hsq b).trans hfa.symm)
    rwa [heq]

/-- Characteristic-two convenience wrapper for `purelyInseparableHomeomorph`. -/
def purelyInseparableHomeomorphOfCharTwo [CharP B 2] (f : A →+* B) (hf : Function.Injective f)
    (hsq : ∀ b : B, b ^ 2 ∈ Set.range f) :
    PrimeSpectrum B ≃ₜ PrimeSpectrum A :=
  purelyInseparableHomeomorph f (by exact_mod_cast CharP.cast_eq_zero B 2) hf hsq

theorem two_eq_zero_of_algebra {K : Type*} [Field K] [CharP K 2] (R : Type*) [CommRing R]
    [Algebra K R] : (2 : R) = 0 := by
  have h : ((2 : ℕ) : K) = 0 := CharP.cast_eq_zero K 2
  have hR : ((2 : ℕ) : R) = 0 := by
    rw [← map_natCast (algebraMap K R), h, map_zero]
  simpa using hR

private theorem subalgebra_val_toRingHom_injective {K B : Type*} [Field K] [CommRing B]
    [Algebra K B] (S : Subalgebra K B) : Function.Injective S.val.toRingHom :=
  fun _ _ h => Subtype.ext h

private theorem subalgebra_val_sq_mem {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    (S : Subalgebra K B) (hsq : ∀ b : B, b ^ 2 ∈ S) (b : B) :
    b ^ 2 ∈ Set.range S.val.toRingHom :=
  ⟨⟨b ^ 2, hsq b⟩, rfl⟩

/-- For a subalgebra `S ⊆ B` containing all squares in characteristic two, the inverse of
`PrimeSpectrum.comap S.val` sends `q` to `{b : B | ⟨b ^ 2, _⟩ ∈ q}`. -/
theorem purelyInseparableHomeomorph_subalgebra_symm_mem {K : Type*} [Field K] [CharP K 2]
    [Algebra K B] (S : Subalgebra K B) (hsq : ∀ b : B, b ^ 2 ∈ S)
    (q : PrimeSpectrum S) (b : B) :
    b ∈ ((purelyInseparableHomeomorph S.val.toRingHom
      (two_eq_zero_of_algebra (K := K) B)
      (subalgebra_val_toRingHom_injective S) (subalgebra_val_sq_mem S hsq)).symm q).asIdeal ↔
      (⟨b ^ 2, hsq b⟩ : S) ∈ q.asIdeal := by
  rw [purelyInseparableHomeomorph_symm_mem]
  constructor
  · rintro ⟨a, ha, hfa⟩
    have h : a = ⟨b ^ 2, hsq b⟩ := Subtype.ext hfa
    rwa [← h]
  · intro hb
    exact ⟨⟨b ^ 2, hsq b⟩, hb, rfl⟩

/-- Over a field `K`, tensoring an injective `K`-linear map on the left with any `K`-module
preserves injectivity. -/
private theorem lTensor_injective_of_field {K R M N : Type*} [Field K]
    [AddCommGroup R] [Module K R] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : M →ₗ[K] N} (hf : Function.Injective f) :
    Function.Injective (LinearMap.lTensor R f) := by
  classical
  let b := Module.Basis.ofVectorSpace K R
  let eM := TensorProduct.equivFinsuppOfBasisLeft (N := M) b
  let eN := TensorProduct.equivFinsuppOfBasisLeft (N := N) b
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply eM.injective
  rw [map_zero]
  ext i
  rw [Finsupp.zero_apply]
  apply hf
  rw [map_zero]
  have hcomm : ∀ z : R ⊗[K] M, eN (LinearMap.lTensor R f z) i = f (eM z i) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r m =>
      change eN (r ⊗ₜ[K] f m) i = f (eM (r ⊗ₜ[K] m) i)
      simp only [eM, eN, TensorProduct.equivFinsuppOfBasisLeft_apply,
        TensorProduct.lid_tmul, LinearMap.rTensor_tmul, map_smul]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, Finsupp.add_apply, hz₁, hz₂]
  rw [← hcomm x, hx, map_zero, Finsupp.zero_apply]

/-- **Universal homeomorphism**: if `f : A →ₐ[K] B` is an injective `K`-algebra map over a
characteristic-two field `K` whose image contains all squares of `B`, then for EVERY `K`-algebra
`R`, `PrimeSpectrum (R ⊗[K] B) ≃ₜ PrimeSpectrum (R ⊗[K] A)` via `PrimeSpectrum.comap (id ⊗ f)`. -/
def universalHomeomorph_of_squares {K A B R : Type*} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    (f : A →ₐ[K] B) (hf : Function.Injective f) (hsq : ∀ b : B, b ^ 2 ∈ Set.range f) :
    PrimeSpectrum (R ⊗[K] B) ≃ₜ PrimeSpectrum (R ⊗[K] A) := by
  let g : R ⊗[K] A →ₐ[K] R ⊗[K] B := Algebra.TensorProduct.map (AlgHom.id K R) f
  have h2 : (2 : R ⊗[K] B) = 0 := two_eq_zero_of_algebra (K := K) (R ⊗[K] B)
  have hginj : Function.Injective g.toRingHom := by
    change Function.Injective (LinearMap.lTensor R f.toLinearMap)
    exact lTensor_injective_of_field hf
  have hgsq : ∀ x : R ⊗[K] B, x ^ 2 ∈ Set.range g.toRingHom := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r b =>
      obtain ⟨a, ha⟩ := hsq b
      refine ⟨(r ^ 2) ⊗ₜ[K] a, ?_⟩
      change (r ^ 2) ⊗ₜ[K] (f a) = (r ⊗ₜ[K] b) ^ 2
      rw [ha, Algebra.TensorProduct.tmul_pow]
    | add x y hx hy =>
      obtain ⟨ax, hax⟩ := hx
      obtain ⟨ay, hay⟩ := hy
      refine ⟨ax + ay, ?_⟩
      have hxy : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      rw [map_add, hax, hay, hxy, h2, zero_mul, add_zero]
  exact purelyInseparableHomeomorph g.toRingHom h2 hginj hgsq

/-- A ring isomorphism `e : A ≃+* B` induces a homeomorphism `PrimeSpectrum B ≃ₜ PrimeSpectrum A`. -/
def ringEquivHomeomorph (e : A ≃+* B) : PrimeSpectrum B ≃ₜ PrimeSpectrum A where
  toFun := PrimeSpectrum.comap e.toRingHom
  invFun := PrimeSpectrum.comap e.symm.toRingHom
  left_inv p := by
    ext b
    change e (e.symm b) ∈ p.asIdeal ↔ b ∈ p.asIdeal
    rw [e.apply_symm_apply]
  right_inv q := by
    ext a
    change e.symm (e a) ∈ q.asIdeal ↔ a ∈ q.asIdeal
    rw [e.symm_apply_apply]
  continuous_toFun := PrimeSpectrum.continuous_comap e.toRingHom
  continuous_invFun := PrimeSpectrum.continuous_comap e.symm.toRingHom

section RadicalIdealCorrespondence

variable (f : A →+* B) (h2 : (2 : B) = 0) (hf : Function.Injective f)
  (hsq : ∀ b : B, b ^ 2 ∈ Set.range f)

theorem comap_squareLift_isRadical {J : Ideal A} (hJ : J.IsRadical) :
    (J.comap (squareLift f h2 hf hsq)).IsRadical := by
  rintro b ⟨n, hn⟩
  rw [Ideal.mem_comap, map_pow] at hn
  exact hJ ⟨n, hn⟩

theorem comap_squareLift_eq_radical_map {J : Ideal A} (hJ : J.IsRadical) :
    J.comap (squareLift f h2 hf hsq) = (J.map f).radical := by
  apply le_antisymm
  · intro b hb
    refine ⟨2, ?_⟩
    rw [← apply_squareLift f h2 hf hsq b]
    exact Ideal.mem_map_of_mem f hb
  · rintro b ⟨n, hn⟩
    have hmap_le : J.map f ≤ J.comap (squareLift f h2 hf hsq) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_comap, squareLift_apply]
      exact J.pow_mem_of_mem ha 2 (by decide)
    exact comap_squareLift_isRadical f h2 hf hsq hJ ⟨n, hmap_le hn⟩

theorem comap_f_comap_squareLift {J : Ideal A} (hJ : J.IsRadical) :
    (J.comap (squareLift f h2 hf hsq)).comap f = J := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, squareLift_apply]
  exact ⟨fun h => hJ ⟨2, h⟩, fun h => J.pow_mem_of_mem h 2 (by decide)⟩

theorem comap_squareLift_comap_f {I : Ideal B} (hI : I.IsRadical) :
    (I.comap f).comap (squareLift f h2 hf hsq) = I := by
  ext b
  rw [Ideal.mem_comap, Ideal.mem_comap, apply_squareLift]
  exact ⟨fun h => hI ⟨2, h⟩, fun h => I.pow_mem_of_mem h 2 (by decide)⟩

theorem zeroLocus_comap_squareLift (J : Ideal A) :
    PrimeSpectrum.zeroLocus (J.comap (squareLift f h2 hf hsq) : Set B) =
      (purelyInseparableHomeomorph f h2 hf hsq).symm '' PrimeSpectrum.zeroLocus (J : Set A) := by
  ext p
  rw [PrimeSpectrum.mem_zeroLocus]
  constructor
  · intro hp
    refine ⟨purelyInseparableHomeomorph f h2 hf hsq p, ?_,
      (purelyInseparableHomeomorph f h2 hf hsq).symm_apply_apply p⟩
    rw [PrimeSpectrum.mem_zeroLocus]
    intro a ha
    have hfa : f a ∈ J.comap (squareLift f h2 hf hsq) := by
      rw [Ideal.mem_comap, squareLift_apply]
      exact J.pow_mem_of_mem ha 2 (by decide)
    exact hp hfa
  · rintro ⟨q, hq, rfl⟩ b hb
    rw [PrimeSpectrum.mem_zeroLocus] at hq
    exact hq hb

end RadicalIdealCorrespondence

end PurelyInseparableHomeomorph

section PsiSpec

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- The canonical evaluation embedding `G.FirstExt →ₐ[K] G.Cone` induced by `red.extEvaluation`. -/
def evalExt (red : G.Reductive) : G.FirstExt →ₐ[K] G.Cone :=
  (G.coneAction red.smooth).firstInvariants.val.comp red.extEvaluation.toAlgHom

theorem evalExt_apply (red : G.Reductive) (x : G.FirstExt) :
    evalExt red x = (red.extEvaluation x).val := rfl

theorem evalExt_injective (red : G.Reductive) : Function.Injective (evalExt red) :=
  Subtype.val_injective.comp red.extEvaluation.injective

theorem evalExt_sq_mem_range (red : G.Reductive) (c : G.Cone) :
    c ^ 2 ∈ Set.range (evalExt red) := by
  have hc : c ^ 2 ∈ (G.coneAction red.smooth).firstInvariants :=
    AlgebraAction.squares_le (G.coneAction red.smooth) (sq_mem K c)
  refine ⟨red.extEvaluation.symm ⟨c ^ 2, hc⟩, ?_⟩
  rw [evalExt_apply, AlgEquiv.apply_symm_apply]

theorem evalT_eq_tateEvaluation (red : G.Reductive) (x : G.T) :
    G.evalT x = (red.tateEvaluation x).val := by
  obtain ⟨a, rfl⟩ := cls_surjective G.σ.toRingHom x
  exact (red.tateEvaluation_fixed a).symm

theorem evalT_injective (red : G.Reductive) : Function.Injective G.evalT := by
  intro x y hxy
  apply red.tateEvaluation.injective
  exact Subtype.ext ((evalT_eq_tateEvaluation red x).symm.trans
    (hxy.trans (evalT_eq_tateEvaluation red y)))

theorem evalT_sq_mem_range (red : G.Reductive) (b : G.Involutions) :
    b ^ 2 ∈ Set.range G.evalT := by
  have hb : b ^ 2 ∈ (G.involutionAction red.smooth).firstInvariants :=
    AlgebraAction.squares_le (G.involutionAction red.smooth) (sq_mem K b)
  refine ⟨red.tateEvaluation.symm ⟨b ^ 2, hb⟩, ?_⟩
  rw [evalT_eq_tateEvaluation red, AlgEquiv.apply_symm_apply]

/-- The purely inseparable homeomorphism `PrimeSpectrum G.Involutions ≃ₜ PrimeSpectrum G.T`. -/
def involutionsSpecEquivTate (red : G.Reductive) :
    PrimeSpectrum G.Involutions ≃ₜ PrimeSpectrum G.T :=
  purelyInseparableHomeomorph G.evalT.toRingHom (two_eq_zero_of_algebra (K := K) G.Involutions)
    (evalT_injective red) (evalT_sq_mem_range red)

/-- The purely inseparable homeomorphism `PrimeSpectrum G.Cone ≃ₜ PrimeSpectrum G.FirstExt`. -/
def coneSpecEquivExt (red : G.Reductive) :
    PrimeSpectrum G.Cone ≃ₜ PrimeSpectrum G.FirstExt :=
  purelyInseparableHomeomorph (evalExt red).toRingHom (two_eq_zero_of_algebra (K := K) G.Cone)
    (evalExt_injective red) (evalExt_sq_mem_range red)

/-- The tangent-correspondence homeomorphism
`ψ : PrimeSpectrum G.Involutions ≃ₜ PrimeSpectrum G.Cone` induced by `φ : G.FirstExt ≃ₐ[K] G.T`
(`prop:tangent`). -/
def psiSpec (red : G.Reductive) (φ : G.FirstExt ≃ₐ[K] G.T) :
    PrimeSpectrum G.Involutions ≃ₜ PrimeSpectrum G.Cone :=
  ((involutionsSpecEquivTate red).trans
    (ringEquivHomeomorph φ.toRingEquiv)).trans (coneSpecEquivExt red).symm

theorem evalExt_equivariant (red : G.Reductive) (g : G.Point K) (x : G.FirstExt) :
    evalExt red (G.extAction.act g x) = actN g (evalExt red x) := by
  obtain ⟨Y, hY, hIso⟩ := red.extEvaluation_rational
  rw [← G.cone_act red.smooth g, evalExt_apply, evalExt_apply]
  have h1 : red.extEvaluation (G.extAction.act g x) = Y.act g (red.extEvaluation x) :=
    (AlgebraAction.Equivariant.on_act hIso.forward g x).symm
  rw [h1]
  exact (AlgebraAction.Equivariant.on_act hY g (red.extEvaluation x)).symm

theorem evalT_equivariant_action (red : G.Reductive) (g : G.Point K) (x : G.T) :
    G.evalT (G.tateAction.act g x) = actI g (G.evalT x) := by
  obtain ⟨Y, hY, hIso⟩ := red.tateEvaluation_rational
  rw [← G.involution_act red.smooth g, evalT_eq_tateEvaluation red, evalT_eq_tateEvaluation red]
  have h1 : red.tateEvaluation (G.tateAction.act g x) = Y.act g (red.tateEvaluation x) :=
    (AlgebraAction.Equivariant.on_act hIso.forward g x).symm
  rw [h1]
  exact (AlgebraAction.Equivariant.on_act hY g (red.tateEvaluation x)).symm

/-- `psiSpec` is `G(K)`-equivariant whenever `φ` is rationally `G`-equivariant. -/
theorem psiSpec_equivariant (red : G.Reductive) {φ : G.FirstExt ≃ₐ[K] G.T}
    (hφ : RationalIso G.extAction G.tateAction φ) (g : G.Point K)
    (p : PrimeSpectrum G.Involutions) :
    psiSpec red φ (PrimeSpectrum.comap (actI g).toRingHom p) =
      PrimeSpectrum.comap (actN g).toRingHom (psiSpec red φ p) := by
  apply (coneSpecEquivExt red).injective
  rw [psiSpec, Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  ext x
  have hpsi : coneSpecEquivExt red (psiSpec red φ p) =
      PrimeSpectrum.comap φ.toRingHom (PrimeSpectrum.comap G.evalT.toRingHom p) := by
    unfold psiSpec
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rfl
  change actI g (G.evalT (φ x)) ∈ p.asIdeal ↔ actN g (evalExt red x) ∈ (psiSpec red φ p).asIdeal
  rw [← evalExt_equivariant red g x]
  have hmem : evalExt red (G.extAction.act g x) ∈ (psiSpec red φ p).asIdeal ↔
      G.extAction.act g x ∈ (coneSpecEquivExt red (psiSpec red φ p)).asIdeal := Iff.rfl
  rw [hmem, hpsi]
  change actI g (G.evalT (φ x)) ∈ p.asIdeal ↔ G.evalT (φ (G.extAction.act g x)) ∈ p.asIdeal
  have hphi_act : φ (G.extAction.act g x) = G.tateAction.act g (φ x) :=
    (AlgebraAction.Equivariant.on_act hφ.forward g x).symm
  rw [hphi_act, evalT_equivariant_action red g (φ x)]

theorem psiSpec_equivariant_action (red : G.Reductive) {φ : G.FirstExt ≃ₐ[K] G.T}
    (hφ : RationalIso G.extAction G.tateAction φ) (g : G.Point K)
    (p : PrimeSpectrum G.Involutions) :
    psiSpec red φ (PrimeSpectrum.comap ((G.involutionAction red.smooth).act g).toRingHom p) =
      PrimeSpectrum.comap ((G.coneAction red.smooth).act g).toRingHom (psiSpec red φ p) := by
  rw [G.involution_act red.smooth g, G.cone_act red.smooth g]
  exact psiSpec_equivariant red hφ g p

/-- `psiSpec` preserves closed `G(K)`-stable subsets. -/
theorem psiSpec_preserves_closed_stable (red : G.Reductive) {φ : G.FirstExt ≃ₐ[K] G.T}
    (hφ : RationalIso G.extAction G.tateAction φ) {s : Set (PrimeSpectrum G.Involutions)}
    (hclosed : IsClosed s)
    (hstab : ∀ g : G.Point K, PrimeSpectrum.comap (actI g).toRingHom ⁻¹' s = s) :
    IsClosed (psiSpec red φ '' s) ∧
      ∀ g : G.Point K,
        PrimeSpectrum.comap (actN g).toRingHom ⁻¹' (psiSpec red φ '' s) = psiSpec red φ '' s := by
  refine ⟨(psiSpec red φ).isClosedMap s hclosed, fun g => ?_⟩
  ext q
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨p, hp, hqp⟩
    refine ⟨(psiSpec red φ).symm q, ?_, (psiSpec red φ).apply_symm_apply q⟩
    have hpeq : PrimeSpectrum.comap (actI g).toRingHom ((psiSpec red φ).symm q) = p := by
      apply (psiSpec red φ).injective
      rw [hqp, psiSpec_equivariant red hφ g, Homeomorph.apply_symm_apply]
    have hmem : (psiSpec red φ).symm q ∈ PrimeSpectrum.comap (actI g).toRingHom ⁻¹' s := by
      change PrimeSpectrum.comap (actI g).toRingHom ((psiSpec red φ).symm q) ∈ s
      rwa [hpeq]
    rwa [hstab g] at hmem
  · rintro ⟨p, hp, rfl⟩
    refine ⟨PrimeSpectrum.comap (actI g).toRingHom p, ?_,
      psiSpec_equivariant red hφ g p⟩
    have hmem : p ∈ PrimeSpectrum.comap (actI g).toRingHom ⁻¹' s := by
      rwa [hstab g]
    exact hmem

/-- `psiSpec` preserves irreducible components. -/
theorem psiSpec_preserves_irreducibleComponents (red : G.Reductive) (φ : G.FirstExt ≃ₐ[K] G.T)
    (s : Set (PrimeSpectrum G.Involutions)) :
    s ∈ irreducibleComponents (PrimeSpectrum G.Involutions) ↔
      psiSpec red φ '' s ∈ irreducibleComponents (PrimeSpectrum G.Cone) := by
  let e := psiSpec red φ
  constructor
  · intro hs
    refine ⟨hs.1.image e e.continuous.continuousOn, fun t ht hsub => ?_⟩
    have ht' : IsIrreducible (e.symm '' t) := ht.image e.symm e.symm.continuous.continuousOn
    have hsub' : s ⊆ e.symm '' t := by
      intro x hx
      exact ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    have heq : e.symm '' t ⊆ s := hs.2 ht' hsub'
    intro y hy
    exact ⟨e.symm y, heq ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  · intro hs
    have hsymm : e.symm '' (e '' s) = s := by
      ext x; simp [e]
    rw [← hsymm]
    refine ⟨hs.1.image e.symm e.symm.continuous.continuousOn, fun t ht hsub => ?_⟩
    have ht' : IsIrreducible (e '' t) := ht.image e e.continuous.continuousOn
    have hsub' : e '' s ⊆ e '' t := by
      intro y hy
      exact ⟨e.symm y, hsub ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
    have heq : e '' t ⊆ e '' s := hs.2 ht' hsub'
    intro x hx
    exact ⟨e x, heq ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

/-- The radical ideal of `G.Cone` corresponding to a radical ideal `I_Z : Ideal G.Involutions`
under `psiSpec red φ`. -/
def psiIdeal (red : G.Reductive) (φ : G.FirstExt ≃ₐ[K] G.T) (I_Z : Ideal G.Involutions) :
    Ideal G.Cone :=
  ((I_Z.comap G.evalT.toRingHom).comap φ.toRingHom).comap
    (squareLift (evalExt red).toRingHom (two_eq_zero_of_algebra (K := K) G.Cone)
      (evalExt_injective red) (evalExt_sq_mem_range red))

theorem psiIdeal_isRadical (red : G.Reductive) (φ : G.FirstExt ≃ₐ[K] G.T)
    {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical) :
    (psiIdeal red φ I_Z).IsRadical := by
  apply comap_squareLift_isRadical
  rintro x ⟨n, hn⟩
  rw [Ideal.mem_comap, Ideal.mem_comap, map_pow, map_pow] at hn
  exact hI ⟨n, hn⟩

theorem psiIdeal_comap_evalExt (red : G.Reductive) (φ : G.FirstExt ≃ₐ[K] G.T)
    {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical) :
    (psiIdeal red φ I_Z).comap (evalExt red).toRingHom =
      (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom := by
  apply comap_f_comap_squareLift
  rintro x ⟨n, hn⟩
  rw [Ideal.mem_comap, Ideal.mem_comap, map_pow, map_pow] at hn
  exact hI ⟨n, hn⟩

theorem zeroLocus_psiIdeal (red : G.Reductive) (φ : G.FirstExt ≃ₐ[K] G.T)
    (I_Z : Ideal G.Involutions) :
    PrimeSpectrum.zeroLocus (psiIdeal red φ I_Z : Set G.Cone) =
      psiSpec red φ '' PrimeSpectrum.zeroLocus (I_Z : Set G.Involutions) := by
  rw [psiIdeal, zeroLocus_comap_squareLift]
  ext q
  simp only [Set.mem_image, PrimeSpectrum.mem_zeroLocus]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(involutionsSpecEquivTate red).symm ((ringEquivHomeomorph φ.toRingEquiv).symm r),
      ?_, ?_⟩
    · intro b hb
      have hb2 : G.evalT (squareLift G.evalT.toRingHom
          (two_eq_zero_of_algebra (K := K) G.Involutions)
          (evalT_injective red) (evalT_sq_mem_range red) b) = b ^ 2 :=
        apply_squareLift _ _ _ _ b
      have hsqI : b ^ 2 ∈ I_Z := I_Z.pow_mem_of_mem hb 2 (by decide)
      have hlift : squareLift G.evalT.toRingHom
          (two_eq_zero_of_algebra (K := K) G.Involutions)
          (evalT_injective red) (evalT_sq_mem_range red) b ∈ I_Z.comap G.evalT.toRingHom := by
        change G.evalT _ ∈ I_Z
        rw [hb2]; exact hsqI
      have hphi : φ.symm (squareLift G.evalT.toRingHom
          (two_eq_zero_of_algebra (K := K) G.Involutions)
          (evalT_injective red) (evalT_sq_mem_range red) b) ∈
          (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom := by
        change φ (φ.symm _) ∈ I_Z.comap G.evalT.toRingHom
        rw [AlgEquiv.apply_symm_apply]; exact hlift
      exact hr hphi
    · unfold psiSpec
      rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
        Homeomorph.apply_symm_apply]
      rfl
  · rintro ⟨p, hp, rfl⟩
    refine ⟨PrimeSpectrum.comap φ.toRingHom (PrimeSpectrum.comap G.evalT.toRingHom p), ?_, rfl⟩
    intro x hx
    exact hp hx

theorem psiIdeal_G_stable (red : G.Reductive) {φ : G.FirstExt ≃ₐ[K] G.T}
    (hφ : RationalIso G.extAction G.tateAction φ) {I_Z : Ideal G.Involutions}
    (hstab : ∀ g : G.Point K, I_Z.comap (actI g).toRingHom = I_Z) (g : G.Point K) :
    (psiIdeal red φ I_Z).comap (actN g).toRingHom = psiIdeal red φ I_Z := by
  ext c
  change G.evalT (φ (squareLift (evalExt red).toRingHom _ _ _ (actN g c))) ∈ I_Z ↔
    G.evalT (φ (squareLift (evalExt red).toRingHom _ _ _ c)) ∈ I_Z
  have hlift : squareLift (evalExt red).toRingHom (two_eq_zero_of_algebra (K := K) G.Cone)
      (evalExt_injective red) (evalExt_sq_mem_range red) (actN g c) =
      G.extAction.act g (squareLift (evalExt red).toRingHom (two_eq_zero_of_algebra (K := K) G.Cone)
        (evalExt_injective red) (evalExt_sq_mem_range red) c) := by
    apply evalExt_injective red
    have h1 := apply_squareLift (evalExt red).toRingHom (two_eq_zero_of_algebra (K := K) G.Cone)
      (evalExt_injective red) (evalExt_sq_mem_range red) (actN g c)
    have h2 := apply_squareLift (evalExt red).toRingHom (two_eq_zero_of_algebra (K := K) G.Cone)
      (evalExt_injective red) (evalExt_sq_mem_range red) c
    change (evalExt red).toRingHom _ = evalExt red _
    rw [h1, evalExt_equivariant red g]
    change (actN g c) ^ 2 = actN g ((evalExt red).toRingHom _)
    rw [h2, map_pow]
  have hphi_act : φ (G.extAction.act g (squareLift (evalExt red).toRingHom
      (two_eq_zero_of_algebra (K := K) G.Cone) (evalExt_injective red)
      (evalExt_sq_mem_range red) c)) =
      G.tateAction.act g (φ (squareLift (evalExt red).toRingHom
        (two_eq_zero_of_algebra (K := K) G.Cone) (evalExt_injective red)
        (evalExt_sq_mem_range red) c)) :=
    (AlgebraAction.Equivariant.on_act hφ.forward g _).symm
  rw [hlift, hphi_act, evalT_equivariant_action red g]
  exact SetLike.ext_iff.mp (hstab g) _

end PsiSpec

/-! ## Shared Infrastructure: `ℕ`-graded algebras and constant extended Rees equivalences -/

section NatGrading

variable {K A₀ A : Type} [Field K] [CommRing A₀] [Algebra K A₀] [CommRing A] [Algebra K A]

/-- An internal `ℕ`-grading on a commutative `K`-algebra `A₀`, specified by its `K`-linear
homogeneous projections `proj : ℕ → A₀ →ₗ[K] A₀`. -/
structure NatGrading (K A₀ : Type) [Field K] [CommRing A₀] [Algebra K A₀] where
  proj : ℕ → A₀ →ₗ[K] A₀
  proj_idem : ∀ q i x, proj q (proj i x) = if q = i then proj i x else 0
  decompose : ∀ x : A₀, ∃ S : Finset ℕ, ∑ q ∈ S, proj q x = x
  proj_one : ∀ q, proj q 1 = if q = 0 then 1 else 0
  proj_mul : ∀ r p q x y,
    proj r (proj p x * proj q y) = if r = p + q then proj p x * proj q y else 0

namespace NatGrading

variable (gr : NatGrading K A₀)

/-- The degree-`q` homogeneous subspace of `A₀`. -/
def degSpace (q : ℕ) : Submodule K A₀ := LinearMap.range (gr.proj q)

theorem mem_degSpace_iff (q : ℕ) (x : A₀) : x ∈ gr.degSpace q ↔ gr.proj q x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [gr.proj_idem, ite_eq_left rfl]
  · intro hx
    exact ⟨x, hx⟩

theorem proj_mem_degSpace (q : ℕ) (x : A₀) : gr.proj q x ∈ gr.degSpace q :=
  ⟨x, rfl⟩

theorem proj_algebraMap (q : ℕ) (c : K) :
    gr.proj q (algebraMap K A₀ c) = if q = 0 then algebraMap K A₀ c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, gr.proj_one]
  split_ifs <;> simp

theorem proj_mul_eq (r : ℕ) (x y : A₀) (Sx Sy : Finset ℕ)
    (hSx : ∑ p ∈ Sx, gr.proj p x = x) (hSy : ∑ q ∈ Sy, gr.proj q y = y) :
    gr.proj r (x * y) =
      ∑ p ∈ Sx, ∑ q ∈ Sy, if r = p + q then gr.proj p x * gr.proj q y else 0 := by
  conv_lhs => rw [← hSx, ← hSy, Finset.sum_mul]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => gr.proj_mul r p q x y

theorem proj_eq_zero_of_notMem {x : A₀} {S : Finset ℕ} (hS : ∑ q ∈ S, gr.proj q x = x)
    {k : ℕ} (hk : k ∉ S) : gr.proj k x = 0 := by
  conv_lhs => rw [← hS]
  rw [map_sum]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [gr.proj_idem, ite_eq_right (fun h : k = q => hk (h ▸ hq))]

/-- The decreasing tail ideal filtration `tail q = ⨁_{j ≥ q} A₀_j`. -/
def tail (q : ℕ) : Ideal A₀ where
  carrier := {x | ∀ j < q, gr.proj j x = 0}
  zero_mem' j _ := map_zero _
  add_mem' {x y} hx hy j hj := by rw [map_add, hx j hj, hy j hj, add_zero]
  smul_mem' a x hx j hj := by
    obtain ⟨Sa, hSa⟩ := gr.decompose a
    obtain ⟨Sx, hSx⟩ := gr.decompose x
    change gr.proj j (a * x) = 0
    rw [gr.proj_mul_eq j a x Sa Sx hSa hSx]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
    split_ifs with hpr
    · rw [hx r (by omega), mul_zero]
    · rfl

theorem mem_tail_iff (q : ℕ) (x : A₀) : x ∈ gr.tail q ↔ ∀ j < q, gr.proj j x = 0 := Iff.rfl

instance tail_filtration : Symbol.Filtration gr.tail where
  zero := by
    rw [Ideal.eq_top_iff_one]
    exact fun j hj => (Nat.not_lt_zero j hj).elim
  down {m n} hmn x hx j hj := hx j (lt_of_lt_of_le hj hmn)
  mul m n := by
    rw [Ideal.mul_le]
    intro x hx y hy j hj
    obtain ⟨Sx, hSx⟩ := gr.decompose x
    obtain ⟨Sy, hSy⟩ := gr.decompose y
    rw [gr.proj_mul_eq j x y Sx Sy hSx hSy]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
    split_ifs with hpr
    · by_cases hp : p < m
      · rw [hx p hp, zero_mul]
      · rw [hy r (by omega), mul_zero]
    · rfl

/-- The decreasing ideal filtration induced on `A` via `φ : A₀ ≃ₐ[K] A`. -/
def inducedFilt (φ : A₀ ≃ₐ[K] A) (q : ℕ) : Ideal A :=
  (gr.tail q).comap φ.symm.toRingHom

theorem mem_inducedFilt_iff (φ : A₀ ≃ₐ[K] A) (q : ℕ) (a : A) :
    a ∈ gr.inducedFilt φ q ↔ φ.symm a ∈ gr.tail q := Iff.rfl

theorem apply_mem_inducedFilt_iff (φ : A₀ ≃ₐ[K] A) (q : ℕ) (x : A₀) :
    φ x ∈ gr.inducedFilt φ q ↔ x ∈ gr.tail q := by
  rw [mem_inducedFilt_iff, AlgEquiv.symm_apply_apply]

instance inducedFilt_filtration (φ : A₀ ≃ₐ[K] A) : Symbol.Filtration (gr.inducedFilt φ) where
  zero := by
    rw [Ideal.eq_top_iff_one]
    change φ.symm 1 ∈ gr.tail 0
    rw [map_one]
    exact fun j hj => (Nat.not_lt_zero j hj).elim
  down {m n} hmn a ha := Symbol.Filtration.down (W := gr.tail) hmn ha
  mul m n := by
    rw [Ideal.mul_le]
    intro a ha b hb
    change φ.symm (a * b) ∈ gr.tail (m + n)
    rw [map_mul]
    exact Symbol.mul_mem (W := gr.tail) ha hb

/-- Associated graded isomorphism `Symbol.Gr (gr.inducedFilt φ) ≃ₐ[K] A₀` sending
`term q (φ x)` to `gr.proj q x`. -/
def grEquiv (φ : A₀ ≃ₐ[K] A) : Symbol.Gr (gr.inducedFilt φ) ≃ₐ[K] A₀ := by
  let pieces : Symbol.OnPieces (gr.inducedFilt φ) A₀ :=
    { val := fun q a _ => gr.proj q (φ.symm a)
      add := fun q a b _ _ => by rw [map_add, map_add]
      kill := fun q a _ ha1 => ha1 q (Nat.lt_succ_self q) }
  let toRing : Symbol.Gr (gr.inducedFilt φ) →+* A₀ :=
    Symbol.ringOfTerms pieces.lift
      (by
        rw [← Symbol.term_one (gr.inducedFilt φ) (Symbol.mem_zero (gr.inducedFilt φ) _),
          pieces.lift_term]
        change gr.proj 0 (φ.symm 1) = 1
        rw [map_one, gr.proj_one, ite_eq_left rfl])
      (by
        intro m n a b ha hb
        rw [Symbol.term_mul, pieces.lift_term, pieces.lift_term, pieces.lift_term]
        change gr.proj (m + n) (φ.symm (a * b)) =
          gr.proj m (φ.symm a) * gr.proj n (φ.symm b)
        rw [map_mul]
        obtain ⟨Sa, hSa⟩ := gr.decompose (φ.symm a)
        obtain ⟨Sb, hSb⟩ := gr.decompose (φ.symm b)
        rw [gr.proj_mul_eq (m + n) (φ.symm a) (φ.symm b) Sa Sb hSa hSb]
        have hterm : ∀ p ∈ Sa, ∀ r ∈ Sb,
            (if m + n = p + r then gr.proj p (φ.symm a) * gr.proj r (φ.symm b) else 0) =
              if p = m ∧ r = n then gr.proj m (φ.symm a) * gr.proj n (φ.symm b) else 0 := by
          intro p _ r _
          by_cases hpr : p = m ∧ r = n
          · rcases hpr with ⟨rfl, rfl⟩
            simp
          · rw [ite_eq_right hpr]
            split_ifs with hsum
            · by_cases hp : p < m
              · exact mul_eq_zero_of_left (ha p hp) _
              · have hr : r < n := by omega
                exact mul_eq_zero_of_right _ (hb r hr)
            · rfl
        calc
          ∑ p ∈ Sa, ∑ r ∈ Sb,
              (if m + n = p + r then gr.proj p (φ.symm a) * gr.proj r (φ.symm b) else 0)
            = ∑ p ∈ Sa, ∑ r ∈ Sb,
                (if p = m ∧ r = n then gr.proj m (φ.symm a) * gr.proj n (φ.symm b) else 0) :=
              Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => hterm p hp r hr
          _ = gr.proj m (φ.symm a) * gr.proj n (φ.symm b) := by
              by_cases hm : m ∈ Sa
              · rw [Finset.sum_eq_single m]
                · by_cases hn : n ∈ Sb
                  · rw [Finset.sum_eq_single n]
                    · simp
                    · intro r _ hrn; simp [hrn]
                    · intro hnot; exact (hnot hn).elim
                  · rw [gr.proj_eq_zero_of_notMem hSb hn, mul_zero]
                    refine Finset.sum_eq_zero fun r hr => ?_
                    simp [show r ≠ n from fun h => hn (h ▸ hr)]
                · intro p _ hpm
                  refine Finset.sum_eq_zero fun r _ => ?_
                  simp [hpm]
                · intro hnot; exact (hnot hm).elim
              · rw [gr.proj_eq_zero_of_notMem hSa hm, zero_mul]
                refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun r _ => ?_
                simp [show p ≠ m from fun h => hm (h ▸ hp)])
  let toAlg : Symbol.Gr (gr.inducedFilt φ) →ₐ[K] A₀ :=
    { toRingHom := toRing
      commutes' := fun c => by
        change toRing (algebraMap K (Symbol.Gr (gr.inducedFilt φ)) c) = algebraMap K A₀ c
        rw [Symbol.gr_algebraMap]
        change pieces.lift (Symbol.term (gr.inducedFilt φ) 0 (algebraMap K A c) _) = _
        rw [pieces.lift_term]
        change gr.proj 0 (φ.symm (algebraMap K A c)) = algebraMap K A₀ c
        rw [AlgEquiv.commutes, gr.proj_algebraMap, ite_eq_left rfl] }
  have hproj_comm : ∀ (q : ℕ) (z : Symbol.Gr (gr.inducedFilt φ)),
      gr.proj q (toAlg z) = toAlg (Symbol.proj (gr.inducedFilt φ) q z) := by
    intro q z
    induction z using Symbol.gr_induction (gr.inducedFilt φ) with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | hom n a ha =>
      rw [Symbol.proj_term]
      change gr.proj q (pieces.lift (Symbol.term (gr.inducedFilt φ) n a ha)) = _
      rw [pieces.lift_term]
      change gr.proj q (gr.proj n (φ.symm a)) = _
      rw [gr.proj_idem]
      split_ifs with hqn
      · subst hqn
        exact (pieces.lift_term q a ha).symm
      · rw [map_zero]
  have hinj : Function.Injective toAlg := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply Symbol.gr_ext_zero (gr.inducedFilt φ)
    intro q
    obtain ⟨p, rfl⟩ := Symbol.grMk_surjective (gr.inducedFilt φ) z
    rw [Symbol.proj_grMk]
    have hq : toAlg (Symbol.term (gr.inducedFilt φ) q (p.val.coeff q)
        (Symbol.coeff_mem (gr.inducedFilt φ) p q)) = 0 := by
      rw [← Symbol.proj_grMk, ← hproj_comm, hz, map_zero]
    have hq' : gr.proj q (φ.symm (p.val.coeff q)) = 0 := by
      have hterm : toAlg (Symbol.term (gr.inducedFilt φ) q (p.val.coeff q)
          (Symbol.coeff_mem (gr.inducedFilt φ) p q)) = gr.proj q (φ.symm (p.val.coeff q)) :=
        pieces.lift_term q _ _
      exact hterm.symm.trans hq
    rw [Symbol.term_eq_zero_iff]
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact Symbol.coeff_mem (gr.inducedFilt φ) p q j hlt
    · exact hq'
  have hsurj : Function.Surjective toAlg := by
    intro x
    obtain ⟨S, hS⟩ := gr.decompose x
    have hmem : ∀ q : ℕ, φ (gr.proj q x) ∈ gr.inducedFilt φ q := fun q => by
      rw [gr.apply_mem_inducedFilt_iff]
      intro j hj
      rw [gr.proj_idem, ite_eq_right (ne_of_lt hj)]
    refine ⟨∑ q ∈ S, Symbol.term (gr.inducedFilt φ) q (φ (gr.proj q x)) (hmem q), ?_⟩
    rw [map_sum]
    calc
      ∑ q ∈ S, toAlg (Symbol.term (gr.inducedFilt φ) q (φ (gr.proj q x)) (hmem q))
        = ∑ q ∈ S, gr.proj q x := by
            refine Finset.sum_congr rfl fun q _ => ?_
            have hterm : toAlg (Symbol.term (gr.inducedFilt φ) q (φ (gr.proj q x)) (hmem q)) =
                gr.proj q (φ.symm (φ (gr.proj q x))) := pieces.lift_term q _ _
            rw [hterm, AlgEquiv.symm_apply_apply, gr.proj_idem, ite_eq_left rfl]
      _ = x := hS
  exact AlgEquiv.ofBijective toAlg ⟨hinj, hsurj⟩

theorem grEquiv_term (φ : A₀ ≃ₐ[K] A) (q : ℕ) (a : A) (ha : a ∈ gr.inducedFilt φ q) :
    gr.grEquiv φ (Symbol.term (gr.inducedFilt φ) q a ha) = gr.proj q (φ.symm a) :=
  Symbol.OnPieces.lift_term _ q a ha

private theorem coeff_finset_sum {ι R M : Type*} [CommSemiring R] [AddCommMonoid M]
    (s : Finset ι) (f : ι → AddMonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private theorem subalgebra_coe_finset_sum {R B ι : Type*} [CommSemiring R] [Semiring B]
    [Algebra R B] (S : Subalgebra R B) (s : Finset ι) (f : ι → S) :
    ((∑ i ∈ s, f i : S) : B) = ∑ i ∈ s, (f i : B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem t_pow_val_gen {R : Type} [CommRing R] [Algebra K R]
    (W : ℕ → Ideal R) [Symbol.Filtration W] (n : ℕ) :
    ((Family.t K W) ^ n).val = AddMonoidAlgebra.single (n : ℤ) (1 : R) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, Subalgebra.coe_mul, ih, Family.t, Increasing.parameter_val,
      AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_succ]

private theorem coeff_mul_single_one_gen {R : Type} [CommRing R]
    (f : AddMonoidAlgebra R ℤ) (k m : ℤ) :
    (f * AddMonoidAlgebra.single k (1 : R)).coeff m = f.coeff (m - k) := by
  rw [AddMonoidAlgebra.coeff_mul]
  have hinner : ∀ m₁ r₁,
      ((AddMonoidAlgebra.single k (1 : R)).coeff.sum fun m₂ r₂ =>
        if m₁ + m₂ = m then r₁ * r₂ else 0) = if m₁ = m - k then r₁ else 0 := by
    intro m₁ r₁
    change (Finsupp.single k (1 : R)).sum (fun m₂ r₂ => if m₁ + m₂ = m then r₁ * r₂ else 0) = _
    rw [Finsupp.sum_single_index (by simp), mul_one]
    by_cases h : m₁ = m - k
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  simp_rw [hinner]
  rw [Finsupp.sum]
  by_cases hm : m - k ∈ f.coeff.support
  · rw [Finset.sum_eq_single (m - k)]
    · rw [ite_eq_left rfl]
    · intro a _ ha; exact ite_eq_right ha
    · intro hnot; exact (hnot hm).elim
  · rw [Finset.sum_eq_zero (fun a ha => ite_eq_right (fun h : a = m - k => hm (h ▸ ha)))]
    exact (Finsupp.notMem_support_iff.mp hm).symm

/-- The `K`-algebra map `A₀ →ₐ[K] Family.Rees K (gr.inducedFilt φ)` sending `x` to
`∑ q, φ (gr.proj q x) · t^{-q}`. -/
def toReesBase (φ : A₀ ≃ₐ[K] A) : A₀ →ₐ[K] Family.Rees K (gr.inducedFilt φ) :=
  let toFun : A₀ → Family.Rees K (gr.inducedFilt φ) := fun x =>
    ⟨∑ i ∈ (gr.decompose x).choose,
      AddMonoidAlgebra.single (-(i : ℤ)) (φ (gr.proj i x)), by
      intro m
      change (∑ i ∈ (gr.decompose x).choose,
        AddMonoidAlgebra.single (-(i : ℤ)) (φ (gr.proj i x))).coeff m ∈
          gr.inducedFilt φ (-m).toNat
      rw [coeff_finset_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        rw [gr.apply_mem_inducedFilt_iff]
        intro j hj
        have hji : j < i := by omega
        rw [gr.proj_idem, ite_eq_right (ne_of_lt hji)]
      · exact Ideal.zero_mem _⟩
  have hcoeff : ∀ (x : A₀) (m : ℤ),
      (toFun x).val.coeff m =
        if 0 ≤ -m then φ (gr.proj (-m).toNat x) else 0 := by
    intro x m
    change (∑ i ∈ (gr.decompose x).choose,
      AddMonoidAlgebra.single (-(i : ℤ)) (φ (gr.proj i x))).coeff m = _
    rw [coeff_finset_sum]
    have hsum := (gr.decompose x).choose_spec
    split_ifs with hm
    · let q := (-m).toNat
      have hmq : -(q : ℤ) = m := by omega
      by_cases hqS : q ∈ (gr.decompose x).choose
      · rw [Finset.sum_eq_single q]
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left hmq]
        · intro i _ hiq
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]
        · intro hnot; exact (hnot hqS).elim
      · have hzero : gr.proj q x = 0 := gr.proj_eq_zero_of_notMem hsum hqS
        rw [hzero, map_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_right (fun h : -(i : ℤ) = m => by
            have hiq : i = q := by omega
            subst hiq; exact hqS hi)]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]
  { toFun := toFun
    map_one' := by
      apply Subtype.ext; apply AddMonoidAlgebra.ext; ext m
      rw [hcoeff 1 m]
      change _ = (AddMonoidAlgebra.single (0 : ℤ) (1 : A)).coeff m
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, gr.proj_one]
      split_ifs with h1 h2 h3 h3 <;> try omega
      · exact map_one φ
      · exact map_zero φ
      · rfl
    map_mul' := fun x y => by
      apply Subtype.ext; apply AddMonoidAlgebra.ext; ext m
      rw [Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul, hcoeff (x * y) m]
      obtain ⟨Sx, hSx⟩ := gr.decompose x
      obtain ⟨Sy, hSy⟩ := gr.decompose y
      have hsubx : (toFun x).val.coeff.support ⊆ Sx.image (fun i : ℕ => -(i : ℤ)) := by
        intro a ha
        rw [Finsupp.mem_support_iff, hcoeff x a] at ha
        split_ifs at ha with ha0
        · let i := (-a).toNat
          have hi : i ∈ Sx := by
            by_contra hnot
            exact ha (by rw [gr.proj_eq_zero_of_notMem hSx hnot, map_zero])
          exact Finset.mem_image.mpr ⟨i, hi, by omega⟩
        · exact (ha rfl).elim
      have hsuby : (toFun y).val.coeff.support ⊆ Sy.image (fun j : ℕ => -(j : ℤ)) := by
        intro b hb
        rw [Finsupp.mem_support_iff, hcoeff y b] at hb
        split_ifs at hb with hb0
        · let j := (-b).toNat
          have hj : j ∈ Sy := by
            by_contra hnot
            exact hb (by rw [gr.proj_eq_zero_of_notMem hSy hnot, map_zero])
          exact Finset.mem_image.mpr ⟨j, hj, by omega⟩
        · exact (hb rfl).elim
      have hlhs :
          ∑ a ∈ (toFun x).val.coeff.support, ∑ b ∈ (toFun y).val.coeff.support,
            (if a + b = m then (toFun x).val.coeff a * (toFun y).val.coeff b else 0) =
          ∑ a ∈ Sx.image (fun i : ℕ => -(i : ℤ)),
            ∑ b ∈ Sy.image (fun j : ℕ => -(j : ℤ)),
              (if a + b = m then (toFun x).val.coeff a * (toFun y).val.coeff b else 0) := by
        rw [Finset.sum_subset hsubx (fun a _ ha => Finset.sum_eq_zero fun b _ => by
          rw [Finsupp.notMem_support_iff.mp ha, zero_mul, ite_self])]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_subset hsuby (fun b _ hb => by
          rw [Finsupp.notMem_support_iff.mp hb, mul_zero, ite_self])]
      have hfinal :
          ∑ a ∈ Sx.image (fun i : ℕ => -(i : ℤ)),
            ∑ b ∈ Sy.image (fun j : ℕ => -(j : ℤ)),
              (if a + b = m then (toFun x).val.coeff a * (toFun y).val.coeff b else 0) =
          ∑ i ∈ Sx, ∑ j ∈ Sy,
            (if -(i : ℤ) + -(j : ℤ) = m then φ (gr.proj i x * gr.proj j y) else 0) := by
        rw [Finset.sum_image (fun i _ j _ h => by omega)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hcond
        · rw [hcoeff x (-(i : ℤ)), hcoeff y (-(j : ℤ)),
            ite_eq_left (by omega : 0 ≤ -(-(i : ℤ))),
            ite_eq_left (by omega : 0 ≤ -(-(j : ℤ)))]
          simp only [neg_neg, Int.toNat_natCast, map_mul]
        · rfl
      change _ = ∑ a ∈ (toFun x).val.coeff.support, ∑ b ∈ (toFun y).val.coeff.support,
        (if a + b = m then (toFun x).val.coeff a * (toFun y).val.coeff b else 0)
      rw [hlhs, hfinal]
      split_ifs with hm
      · rw [gr.proj_mul_eq (-m).toNat x y Sx Sy hSx hSy, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hcond : (-m).toNat = i + j
        · rw [ite_eq_left hcond, ite_eq_left (by omega : -(i : ℤ) + -(j : ℤ) = m)]
        · rw [ite_eq_right hcond, map_zero, ite_eq_right (by omega : ¬ -(i : ℤ) + -(j : ℤ) = m)]
      · symm
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        exact ite_eq_right (by omega : ¬ -(i : ℤ) + -(j : ℤ) = m)
    map_zero' := by
      apply Subtype.ext; apply AddMonoidAlgebra.ext; ext m
      rw [hcoeff 0 m]
      change (if 0 ≤ -m then φ (gr.proj (-m).toNat 0) else 0) = 0
      simp
    map_add' := fun x y => by
      apply Subtype.ext; apply AddMonoidAlgebra.ext; ext m
      rw [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        hcoeff (x + y) m, hcoeff x m, hcoeff y m]
      split_ifs <;> simp
    commutes' := fun c => by
      apply Subtype.ext; apply AddMonoidAlgebra.ext; ext m
      rw [hcoeff (algebraMap K A₀ c) m, gr.proj_algebraMap]
      have halg : (algebraMap K (Family.Rees K (gr.inducedFilt φ)) c).val =
          AddMonoidAlgebra.single (0 : ℤ) (algebraMap K A c) := by
        rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul]
        change c • AddMonoidAlgebra.single (0 : ℤ) (1 : A) = _
        rw [AddMonoidAlgebra.smul_single, Algebra.smul_def, mul_one]
      rw [halg, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h1 h2 h3 h3 <;> try omega
      · exact AlgEquiv.commutes φ c
      · exact map_zero φ
      · rfl }

theorem toReesBase_coeff (φ : A₀ ≃ₐ[K] A) (x : A₀) (m : ℤ) :
    (gr.toReesBase φ x).val.coeff m =
      if 0 ≤ -m then φ (gr.proj (-m).toNat x) else 0 := by
  change (∑ i ∈ (gr.decompose x).choose,
    AddMonoidAlgebra.single (-(i : ℤ)) (φ (gr.proj i x))).coeff m = _
  rw [coeff_finset_sum]
  have hsum := (gr.decompose x).choose_spec
  split_ifs with hm
  · let q := (-m).toNat
    have hmq : -(q : ℤ) = m := by omega
    by_cases hqS : q ∈ (gr.decompose x).choose
    · rw [Finset.sum_eq_single q]
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left hmq]
      · intro i _ hiq
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]
      · intro hnot; exact (hnot hqS).elim
    · rw [gr.proj_eq_zero_of_notMem hsum hqS, map_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (fun h : -(i : ℤ) = m => by
          have hiq : i = q := by omega
          subst hiq; exact hqS hi)]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]

/-- The standard `Polynomial K`-algebra structure on `Polynomial B` via `Polynomial.mapRingHom`. -/
@[instance_reducible]
def polyAlgebra (K B : Type) [Field K] [CommRing B] [Algebra K B] :
    Algebra (Polynomial K) (Polynomial B) :=
  (Polynomial.mapRingHom (algebraMap K B)).toAlgebra

/-- The `Polynomial K`-algebra isomorphism `Polynomial A₀ ≃ₐ[Polynomial K] Family.Rees K (gr.inducedFilt φ)`
sending `C x` (`x ∈ gr.degSpace q`) to `φ x · t^{-q}` and `X` to `t`. -/
def constantReesEquiv (φ : A₀ ≃ₐ[K] A) :
    letI := polyAlgebra K A₀
    Polynomial A₀ ≃ₐ[Polynomial K] Family.Rees K (gr.inducedFilt φ) := by
  letI := polyAlgebra K A₀
  let hom : Polynomial A₀ →ₐ[Polynomial K] Family.Rees K (gr.inducedFilt φ) :=
    { toRingHom := Polynomial.eval₂RingHom (gr.toReesBase φ).toRingHom
        (Family.t K (gr.inducedFilt φ))
      commutes' := fun p => by
        change Polynomial.eval₂ (gr.toReesBase φ).toRingHom (Family.t K (gr.inducedFilt φ))
          (p.map (algebraMap K A₀)) = algebraMap (Polynomial K) (Family.Rees K (gr.inducedFilt φ)) p
        rw [Polynomial.eval₂_map]
        have hcomp : (gr.toReesBase φ).toRingHom.comp (algebraMap K A₀) =
            algebraMap K (Family.Rees K (gr.inducedFilt φ)) :=
          RingHom.ext fun c => (gr.toReesBase φ).commutes c
        rw [hcomp]
        rfl }
  have hhom_C : ∀ x, hom (Polynomial.C x) = gr.toReesBase φ x := fun x => Polynomial.eval₂_C _ _
  have hhom_X : hom Polynomial.X = Family.t K (gr.inducedFilt φ) := Polynomial.eval₂_X _ _
  have hmon_hom : ∀ (n q : ℕ) (x : A₀), gr.proj q x = x →
      (hom (Polynomial.monomial n x)).val =
        AddMonoidAlgebra.single ((n : ℤ) - (q : ℤ)) (φ x) := by
    intro n q x hx
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hhom_C, hhom_X,
      Subalgebra.coe_mul, t_pow_val_gen]
    apply AddMonoidAlgebra.ext; ext m
    rw [coeff_mul_single_one_gen, gr.toReesBase_coeff, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · have hdeg : (-(m - (n : ℤ))).toNat = q := by omega
      rw [hdeg, hx]
    · have hne : (-(m - (n : ℤ))).toNat ≠ q := by omega
      rw [← hx, gr.proj_idem, ite_eq_right hne, map_zero]
    · omega
    · rfl
  have hinj : Function.Injective hom := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    ext n
    rw [Polynomial.coeff_zero]
    obtain ⟨S, hS⟩ := gr.decompose (p.coeff n)
    rw [← hS]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hcz : (hom p).val.coeff ((n : ℤ) - (q : ℤ)) = 0 := by rw [hp]; rfl
    have hexp : (hom p).val.coeff ((n : ℤ) - (q : ℤ)) =
        ∑ k ∈ p.support,
          if 0 ≤ (k : ℤ) - ((n : ℤ) - (q : ℤ)) then
            φ (gr.proj ((k : ℤ) - ((n : ℤ) - (q : ℤ))).toNat (p.coeff k))
          else 0 := by
      conv_lhs => rw [p.as_sum_support]
      rw [map_sum, subalgebra_coe_finset_sum, coeff_finset_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hhom_C, hhom_X,
        Subalgebra.coe_mul, t_pow_val_gen, coeff_mul_single_one_gen, gr.toReesBase_coeff]
      have heq : -((n : ℤ) - (q : ℤ) - (k : ℤ)) = (k : ℤ) - ((n : ℤ) - (q : ℤ)) := by ring
      rw [heq]
    have hsum0 : ∑ k ∈ p.support,
        (if 0 ≤ (k : ℤ) - ((n : ℤ) - (q : ℤ)) then
          gr.proj ((k : ℤ) - ((n : ℤ) - (q : ℤ))).toNat (p.coeff k)
        else 0) = 0 := by
      apply φ.injective
      rw [map_sum, map_zero]
      have : ∑ k ∈ p.support, φ (if 0 ≤ (k : ℤ) - ((n : ℤ) - (q : ℤ)) then
            gr.proj ((k : ℤ) - ((n : ℤ) - (q : ℤ))).toNat (p.coeff k) else 0) =
          (hom p).val.coeff ((n : ℤ) - (q : ℤ)) := by
        rw [hexp]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      rw [this, hcz]
    have hpr := congrArg (gr.proj q) hsum0
    rw [map_zero, map_sum] at hpr
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n] at hpr
      · have h1 : (n : ℤ) - ((n : ℤ) - (q : ℤ)) = (q : ℤ) := by ring
        rw [h1, ite_eq_left (Int.natCast_nonneg q), Int.toNat_natCast, gr.proj_idem,
          ite_eq_left rfl] at hpr
        exact hpr
      · intro k _ hkn
        split_ifs with hnn
        · rw [gr.proj_idem, ite_eq_right (by omega)]
        · exact map_zero _
      · intro hnot; exact (hnot hn).elim
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
  have hsurj : Function.Surjective hom := by
    intro y
    change y ∈ hom.range
    rw [← (Family.filtration K (gr.inducedFilt φ)).toIndexedAlgebra.total y]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    let a : A := y.val.coeff i
    have ha : a ∈ gr.inducedFilt φ (-i).toNat := y.property i
    let b : A₀ := φ.symm a
    have hb : b ∈ gr.tail (-i).toNat := ha
    obtain ⟨S, hS⟩ := gr.decompose b
    refine ⟨∑ q ∈ S, if (-i).toNat ≤ q then
        Polynomial.monomial (i + (q : ℤ)).toNat (gr.proj q b) else 0, ?_⟩
    apply Subtype.ext; apply AddMonoidAlgebra.ext; ext m
    rw [map_sum, subalgebra_coe_finset_sum, coeff_finset_sum]
    have hsingle : ∀ q ∈ S,
        ((hom (if (-i).toNat ≤ q then
          Polynomial.monomial (i + (q : ℤ)).toNat (gr.proj q b) else 0)).val).coeff m =
        if m = i then φ (gr.proj q b) else 0 := by
      intro q _
      by_cases hq : (-i).toNat ≤ q
      · rw [ite_eq_left hq, hmon_hom _ q (gr.proj q b) (by rw [gr.proj_idem, ite_eq_left rfl]),
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          show ((i + (q : ℤ)).toNat : ℤ) - (q : ℤ) = i by omega]
        by_cases hm : i = m
        · rw [ite_eq_left hm, ite_eq_left hm.symm]
        · rw [ite_eq_right hm, ite_eq_right (Ne.symm hm)]
      · rw [ite_eq_right hq, hb q (Nat.lt_of_not_le hq), map_zero, map_zero, ite_self]
        rfl
    change (∑ q ∈ S, (hom (if (-i).toNat ≤ q then
        Polynomial.monomial (i + (q : ℤ)).toNat (gr.proj q b) else 0)).val.coeff m) =
      (AddMonoidAlgebra.single i a).coeff m
    rw [Finset.sum_congr rfl hsingle]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : i = m
    · rw [ite_eq_left hm]
      simp only [ite_eq_left hm.symm, ← map_sum, hS]
      exact φ.apply_symm_apply a
    · rw [ite_eq_right hm]
      simp [Ne.symm hm]
  exact AlgEquiv.ofBijective hom ⟨hinj, hsurj⟩

theorem constantReesEquiv_coeff (φ : A₀ ≃ₐ[K] A) (p : Polynomial A₀) (i : ℤ) :
    ((gr.constantReesEquiv φ p).val.coeff i) =
      ∑ k ∈ p.support,
        if 0 ≤ (k : ℤ) - i then
          φ (gr.proj ((k : ℤ) - i).toNat (p.coeff k))
        else 0 := by
  let _ := polyAlgebra K A₀
  have hC : ∀ x, gr.constantReesEquiv φ (Polynomial.C x) = gr.toReesBase φ x :=
    fun x => Polynomial.eval₂_C _ _
  have hX : gr.constantReesEquiv φ Polynomial.X = Family.t K (gr.inducedFilt φ) :=
    Polynomial.eval₂_X _ _
  conv_lhs => rw [p.as_sum_support]
  rw [map_sum, subalgebra_coe_finset_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, hX,
    Subalgebra.coe_mul, t_pow_val_gen, coeff_mul_single_one_gen, gr.toReesBase_coeff]
  have heq : -(i - (k : ℤ)) = (k : ℤ) - i := by ring
  rw [heq]

theorem constantReesEquiv_X (φ : A₀ ≃ₐ[K] A) :
    gr.constantReesEquiv φ Polynomial.X = Family.t K (gr.inducedFilt φ) :=
  Polynomial.eval₂_X _ _

theorem constantReesEquiv_C (φ : A₀ ≃ₐ[K] A) (x : A₀) :
    gr.constantReesEquiv φ (Polynomial.C x) = gr.toReesBase φ x :=
  Polynomial.eval₂_C _ _

/-- The order filtration `gr.tail` packaged as a `Symbol.Filtration` on `A₀` itself. -/
abbrev selfFilt : ℕ → Ideal A₀ :=
  gr.inducedFilt (AlgEquiv.refl : A₀ ≃ₐ[K] A₀)

/-- Constant Rees isomorphism `Polynomial A₀ ≃ₐ[Polynomial K] Family.Rees K gr.selfFilt`. -/
def selfConstantReesEquiv :
    letI := polyAlgebra K A₀
    Polynomial A₀ ≃ₐ[Polynomial K] Family.Rees K gr.selfFilt :=
  gr.constantReesEquiv (AlgEquiv.refl : A₀ ≃ₐ[K] A₀)

/-- Quotient of a `NatGrading` by a homogeneous ideal `J`. -/
def quotient (J : Ideal A₀) (hJ : ∀ x ∈ J, ∀ q : ℕ, gr.proj q x ∈ J) :
    NatGrading K (A₀ ⧸ J) where
  proj q :=
    Submodule.liftQ (J.restrictScalars K) ((Ideal.Quotient.mkₐ K J).toLinearMap.comp (gr.proj q))
      (fun x hx => (Ideal.Quotient.eq_zero_iff_mem).mpr (hJ x hx q))
  proj_idem q i x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J (gr.proj q (gr.proj i a)) =
      if q = i then Ideal.Quotient.mk J (gr.proj i a) else 0
    rw [gr.proj_idem]
    split_ifs <;> simp
  decompose x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨S, hS⟩ := gr.decompose a
    refine ⟨S, ?_⟩
    change ∑ q ∈ S, Ideal.Quotient.mk J (gr.proj q a) = Ideal.Quotient.mk J a
    rw [← map_sum, hS]
  proj_one q := by
    change Ideal.Quotient.mk J (gr.proj q 1) = if q = 0 then 1 else 0
    rw [gr.proj_one]
    split_ifs <;> simp
  proj_mul r p q x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (gr.proj r (gr.proj p a * gr.proj q b)) =
      if r = p + q then Ideal.Quotient.mk J (gr.proj p a) * Ideal.Quotient.mk J (gr.proj q b) else 0
    rw [gr.proj_mul]
    split_ifs <;> simp

/-- Transport a `NatGrading` along a `K`-algebra equivalence `e : A₀ ≃ₐ[K] B₀`. -/
def transport {B₀ : Type} [CommRing B₀] [Algebra K B₀] (e : A₀ ≃ₐ[K] B₀) :
    NatGrading K B₀ where
  proj q := e.toLinearMap.comp ((gr.proj q).comp e.symm.toLinearMap)
  proj_idem q i x := by
    change e (gr.proj q (e.symm (e (gr.proj i (e.symm x))))) = _
    rw [e.symm_apply_apply, gr.proj_idem]
    split_ifs <;> simp
  decompose x := by
    obtain ⟨S, hS⟩ := gr.decompose (e.symm x)
    refine ⟨S, ?_⟩
    change ∑ q ∈ S, e (gr.proj q (e.symm x)) = x
    rw [← map_sum, hS, e.apply_symm_apply]
  proj_one q := by
    change e (gr.proj q (e.symm 1)) = _
    rw [map_one, gr.proj_one]
    split_ifs <;> simp
  proj_mul r p q x y := by
    change e (gr.proj r (e.symm (e (gr.proj p (e.symm x)) * e (gr.proj q (e.symm y))))) = _
    rw [← map_mul, e.symm_apply_apply, gr.proj_mul]
    split_ifs <;> simp

end NatGrading

/-- The canonical `NatGrading` on `G.FirstExt` coming from `G.extInternal`. -/
def firstExtNatGrading {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) : NatGrading K G.FirstExt where
  proj q :=
    { toFun := G.extInternal.proj (q : ℤ)
      map_add' := map_add _
      map_smul' := fun c x => extInternal_proj_smul G (q : ℤ) c x }
  proj_idem q i x := by
    change G.extInternal.proj (q : ℤ) (G.extInternal.proj (i : ℤ) x) = _
    rw [G.extInternal.on_pure (G.extInternal.homogeneous (i : ℤ) x) (q : ℤ)]
    by_cases h : q = i
    · subst h; simp
    · rw [ite_eq_right (by omega), ite_eq_right h]
  decompose := extInternal_decompose_nat
  proj_one q := by
    change G.extInternal.proj (q : ℤ) 1 = _
    rw [G.extInternal.on_pure G.extGrading.one (q : ℤ)]
    by_cases h : q = 0
    · subst h; simp
    · rw [ite_eq_right (by omega), ite_eq_right h]
  proj_mul r p q x y := by
    change G.extInternal.proj (r : ℤ)
        (G.extInternal.proj (p : ℤ) x * G.extInternal.proj (q : ℤ) y) = _
    have hmul : G.extInternal.proj (p : ℤ) x * G.extInternal.proj (q : ℤ) y ∈
        G.extGrading.space ((p : ℤ) + (q : ℤ)) :=
      G.extInternal.multiply (G.extInternal.homogeneous (p : ℤ) x)
        (G.extInternal.homogeneous (q : ℤ) y)
    rw [G.extInternal.on_pure hmul (r : ℤ)]
    by_cases h : r = p + q
    · rw [ite_eq_left (by omega), ite_eq_left h]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h]

end NatGrading

/-! ## Part 2: `prop:tangent` (`eq:orbit-symbol`, constant Rees on `Z`, square-zero nilpotents) -/

section SquareZeroNilpotents

/-- **Square-zero nilpotents in `gr_n S` (`prop:tangent`):**
In any ring `S` with `2 = 0`, ideal `n`, ring homomorphism `f : A →+* S` whose range contains
every square of `S`, and filtration `F` on `A` satisfying `a ∈ F q ↔ f a ∈ n ^ q`,
if `gr_F A` is reduced then every nilpotent element of `gr_n S` satisfies `x ^ 2 = 0`. -/
theorem gr_nilpotent_sq_eq_zero {A S : Type*} [CommRing A] [CommRing S]
    (h2 : (2 : S) = 0) (f : A →+* S) (n : Ideal S) (F : ℕ → Ideal A) [Symbol.Filtration F]
    (hsq : ∀ s : S, s ^ 2 ∈ Set.range f)
    (hfilt : ∀ (q : ℕ) (a : A), a ∈ F q ↔ f a ∈ n ^ q)
    (hred : IsReduced (Symbol.Gr F))
    {x : Symbol.Gr (Symbol.adic n)} (hx : IsNilpotent x) :
    x ^ 2 = 0 := by
  have hf : ∀ (q : ℕ) (a : A), a ∈ F q → f a ∈ (Symbol.adic n) q :=
    fun q a ha => (hfilt q a).mp ha
  let g : Symbol.Gr F →+* Symbol.Gr (Symbol.adic n) := Symbol.mapGr f hf
  have hproj_g : ∀ (q : ℕ) (w : Symbol.Gr F),
      Symbol.proj (Symbol.adic n) q (g w) = g (Symbol.proj F q w) := by
    intro q w
    induction w using Symbol.gr_induction F with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | hom m a ha =>
      rw [Symbol.mapGr_term, Symbol.proj_term, Symbol.proj_term]
      split_ifs with hqm
      · rw [Symbol.mapGr_term]
      · rw [map_zero]
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply Symbol.gr_ext_zero F
    intro q
    obtain ⟨p, rfl⟩ := Symbol.grMk_surjective F z
    rw [Symbol.proj_grMk]
    have hg0 : g (Symbol.term F q (p.val.coeff q) (Symbol.coeff_mem F p q)) = 0 := by
      rw [← Symbol.proj_grMk, ← hproj_g, hz, map_zero]
    rw [Symbol.mapGr_term, Symbol.term_eq_zero_iff] at hg0
    rw [Symbol.term_eq_zero_iff]
    exact (hfilt (q + 1) (p.val.coeff q)).mpr hg0
  have h2gr : (2 : Symbol.Gr (Symbol.adic n)) = 0 := by
    have h1 : (1 : Symbol.Gr (Symbol.adic n)) =
        Symbol.term (Symbol.adic n) 0 1 (Symbol.mem_zero (Symbol.adic n) _) :=
      (Symbol.term_one (Symbol.adic n) (Symbol.mem_zero (Symbol.adic n) _)).symm
    have htwo : (2 : Symbol.Gr (Symbol.adic n)) = 1 + 1 := one_add_one_eq_two.symm
    rw [htwo, h1, Symbol.term_add]
    have h11 : (1 : S) + 1 = 0 := by rw [one_add_one_eq_two, h2]
    rw [Symbol.term_congr (Symbol.adic n) (hb := (Symbol.adic n 0).zero_mem) h11, Symbol.term_zero]
  have hgr_sq : ∀ y : Symbol.Gr (Symbol.adic n), y ^ 2 ∈ Set.range g := by
    intro y
    induction y using Symbol.gr_induction (Symbol.adic n) with
    | zero => exact ⟨0, by rw [map_zero, zero_pow (by decide : 2 ≠ 0)]⟩
    | add u v hu hv =>
      obtain ⟨au, hau⟩ := hu
      obtain ⟨av, hav⟩ := hv
      refine ⟨au + av, ?_⟩
      have huv : (u + v) ^ 2 = u ^ 2 + 2 * (u * v) + v ^ 2 := by ring
      rw [map_add, hau, hav, huv, h2gr, zero_mul, add_zero]
    | hom q s hs =>
      obtain ⟨a, ha⟩ := hsq s
      have hs2 : s ^ 2 ∈ n ^ (q + q) := by
        rw [pow_two, pow_add]
        exact Ideal.mul_mem_mul hs hs
      have haF : a ∈ F (q + q) := (hfilt (q + q) a).mpr (ha.symm ▸ hs2)
      refine ⟨Symbol.term F (q + q) a haF, ?_⟩
      rw [Symbol.mapGr_term, pow_two, Symbol.term_mul]
      exact Symbol.term_congr (Symbol.adic n) (ha.trans (pow_two s))
  obtain ⟨k, hk⟩ := hx
  obtain ⟨z, hz⟩ := hgr_sq x
  have hzk : g (z ^ k) = 0 := by
    rw [map_pow, hz, ← pow_mul, mul_comm, pow_mul, hk, zero_pow (by decide : 2 ≠ 0)]
  have hz0 : z ^ k = 0 := hginj (hzk.trans (map_zero g).symm)
  have hznil : IsNilpotent z := ⟨k, hz0⟩
  rw [← hz, hznil.eq_zero, map_zero]

/-- Characteristic-two convenience wrapper for `gr_nilpotent_sq_eq_zero`. -/
theorem gr_nilpotent_sq_eq_zero_of_charTwo {A S : Type*} [CommRing A] [CommRing S] [CharP S 2]
    (f : A →+* S) (n : Ideal S) (F : ℕ → Ideal A) [Symbol.Filtration F]
    (hsq : ∀ s : S, s ^ 2 ∈ Set.range f)
    (hfilt : ∀ (q : ℕ) (a : A), a ∈ F q ↔ f a ∈ n ^ q)
    (hred : IsReduced (Symbol.Gr F))
    {x : Symbol.Gr (Symbol.adic n)} (hx : IsNilpotent x) :
    x ^ 2 = 0 :=
  gr_nilpotent_sq_eq_zero (by exact_mod_cast CharP.cast_eq_zero S 2) f n F hsq hfilt hred hx

/-- **UNCONDITIONAL square-zero nilpotents in `gr_{n_I} k[I]` for `Z = I`** over **every**
characteristic-two field `K` (requires NO `IsSplitting` and NO `IsAlgClosed`). -/
theorem involution_tangentCone_nilpotent_sq_zero {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (red : G.Reductive)
    {x : Symbol.Gr (Symbol.adic (Highest.involutionMaximal G))} (hx : IsNilpotent x) :
    x ^ 2 = 0 := by
  have hdomExt : IsDomain G.FirstExt :=
    ((Direct.theoremAFields K).at_group G red).cohomology_ring.domain
  have hredGr : IsReduced (Symbol.Gr G.F) :=
    ⟨fun y ⟨k, hk⟩ => by
      apply red.extSymbol.injective
      rw [map_zero]
      have hnil : IsNilpotent (red.extSymbol y) := ⟨k, by rw [← map_pow, hk, map_zero]⟩
      let _ := hdomExt
      exact hnil.eq_zero⟩
  exact gr_nilpotent_sq_eq_zero (two_eq_zero_of_algebra (K := K) G.Involutions)
    G.evalT.toRingHom (Highest.involutionMaximal G) G.F
    (evalT_sq_mem_range red)
    (IntrinsicOrder.mem_F_iff_evalT_mem_involutionMaximal_pow red)
    hredGr hx

end SquareZeroNilpotents

section PropTangent

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
  {φ : G.FirstExt ≃ₐ[K] G.T}

/-- The coordinate ring `k[Z] = k[I] / I_Z` of a closed subscheme `Z ⊆ I`. -/
abbrev kZ (I_Z : Ideal G.Involutions) : Type := G.Involutions ⧸ I_Z

/-- The coordinate ring `k[Z₀] = k[N] / ψ(I_Z)` of the tangent-correspondence image `Z₀ = ψ(Z)`. -/
abbrev kZ₀ (φ : G.FirstExt ≃ₐ[K] G.T) (I_Z : Ideal G.Involutions) : Type :=
  G.Cone ⧸ psiIdeal red φ I_Z

/-- The ideal `n_Z` of `1` in `k[Z]`. -/
def nZ (I_Z : Ideal G.Involutions) : Ideal (kZ I_Z) :=
  Ideal.map (Ideal.Quotient.mk I_Z) (Highest.involutionMaximal G)

/-- Restriction of `G.evalT` to `k[Z]`. -/
def evalTZ (I_Z : Ideal G.Involutions) : G.T →ₐ[K] kZ I_Z :=
  (Ideal.Quotient.mkₐ K I_Z).comp G.evalT

/-- Restriction of `evalExt red` to `k[Z₀]`. -/
def evalExtZ₀ (φ : G.FirstExt ≃ₐ[K] G.T) (I_Z : Ideal G.Involutions) :
    G.FirstExt →ₐ[K] kZ₀ red φ I_Z :=
  (Ideal.Quotient.mkₐ K (psiIdeal red φ I_Z)).comp (evalExt red)

/-- The image subalgebra `A_Z ⊆ k[Z]` of `G.T`. -/
def AZ (I_Z : Ideal G.Involutions) : Subalgebra K (kZ I_Z) :=
  (evalTZ I_Z).range

/-- The image subalgebra `A_{Z₀} ⊆ k[Z₀]` of `G.FirstExt`. -/
def AZ₀ (φ : G.FirstExt ≃ₐ[K] G.T) (I_Z : Ideal G.Involutions) :
    Subalgebra K (kZ₀ red φ I_Z) :=
  (evalExtZ₀ red φ I_Z).range

/-- The surjective `K`-algebra map `G.T →ₐ[K] A_Z`. -/
def toAZ (I_Z : Ideal G.Involutions) : G.T →ₐ[K] AZ I_Z :=
  (evalTZ I_Z).rangeRestrict

/-- The surjective `K`-algebra map `G.FirstExt →ₐ[K] A_{Z₀}`. -/
def toAZ₀ (φ : G.FirstExt ≃ₐ[K] G.T) (I_Z : Ideal G.Involutions) :
    G.FirstExt →ₐ[K] AZ₀ red φ I_Z :=
  (evalExtZ₀ red φ I_Z).rangeRestrict

omit [Algebra.FiniteType K A] in
theorem toAZ_surjective (I_Z : Ideal G.Involutions) : Function.Surjective (toAZ I_Z) :=
  AlgHom.rangeRestrict_surjective (evalTZ I_Z)

omit [Algebra.FiniteType K A] in
theorem ker_toAZ (I_Z : Ideal G.Involutions) :
    RingHom.ker (toAZ I_Z).toRingHom = I_Z.comap G.evalT.toRingHom := by
  ext x
  change (⟨Ideal.Quotient.mk I_Z (G.evalT x), _⟩ : AZ I_Z) = 0 ↔ G.evalT x ∈ I_Z
  rw [Subtype.ext_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem ker_toAZ₀ (φ : G.FirstExt ≃ₐ[K] G.T) {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical) :
    RingHom.ker (toAZ₀ red φ I_Z).toRingHom =
      (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom := by
  rw [← psiIdeal_comap_evalExt red φ hI]
  ext x
  change (⟨Ideal.Quotient.mk (psiIdeal red φ I_Z) (evalExt red x), _⟩ : AZ₀ red φ I_Z) = 0 ↔
    evalExt red x ∈ psiIdeal red φ I_Z
  rw [Subtype.ext_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Canonical isomorphism `G.T ⧸ (I_Z ∩ G.T) ≃ₐ[K] A_Z`. -/
def AZEquivQuot (I_Z : Ideal G.Involutions) :
    (G.T ⧸ I_Z.comap G.evalT.toRingHom) ≃ₐ[K] AZ I_Z :=
  (Ideal.quotientEquivAlgOfEq K (ker_toAZ I_Z).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (toAZ_surjective I_Z))

/-- Canonical isomorphism `G.FirstExt ⧸ (I_{Z₀} ∩ G.FirstExt) ≃ₐ[K] A_{Z₀}`. -/
def AZ₀EquivQuot (φ : G.FirstExt ≃ₐ[K] G.T) {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical) :
    (G.FirstExt ⧸ (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom) ≃ₐ[K] AZ₀ red φ I_Z :=
  (Ideal.quotientEquivAlgOfEq K (ker_toAZ₀ red φ hI).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective (evalExtZ₀ red φ I_Z)))

/-- Proposition `prop:tangent`: the induced algebra isomorphism `φ_Z : A_{Z₀} ≃ₐ[K] A_Z`. -/
def phiZ (φ : G.FirstExt ≃ₐ[K] G.T) {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical) :
    AZ₀ red φ I_Z ≃ₐ[K] AZ I_Z :=
  (AZ₀EquivQuot red φ hI).symm.trans <|
    (Ideal.quotientEquivAlg ((I_Z.comap G.evalT.toRingHom).comap φ.toRingHom)
      (I_Z.comap G.evalT.toRingHom) φ
      (by
        ext a
        constructor
        · intro ha
          have hpre : φ.symm a ∈ (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom := by
            change φ (φ.symm a) ∈ I_Z.comap G.evalT.toRingHom
            rwa [AlgEquiv.apply_symm_apply]
          have hmem := Ideal.mem_map_of_mem φ.toRingHom hpre
          change φ (φ.symm a) ∈ Ideal.map φ.toRingHom _ at hmem
          rw [AlgEquiv.apply_symm_apply] at hmem
          exact hmem
        · intro ha
          have hle : Ideal.map φ.toRingHom ((I_Z.comap G.evalT.toRingHom).comap φ.toRingHom) ≤
              I_Z.comap G.evalT.toRingHom := Ideal.map_comap_le
          exact hle ha)).trans
    (AZEquivQuot I_Z)

theorem phiZ_toAZ₀ (φ : G.FirstExt ≃ₐ[K] G.T) {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical)
    (x : G.FirstExt) :
    phiZ red φ hI (toAZ₀ red φ I_Z x) = toAZ I_Z (φ x) := by
  unfold phiZ
  have h1 : (AZ₀EquivQuot red φ hI).symm (toAZ₀ red φ I_Z x) =
      Ideal.Quotient.mk ((I_Z.comap G.evalT.toRingHom).comap φ.toRingHom) x := by
    apply (AZ₀EquivQuot red φ hI).injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h1]
  rfl

/-- The quotient filtration `F^q A_Z` inherited from `G.F` along `G.T → A_Z`. -/
def FZ (I_Z : Ideal G.Involutions) (q : ℕ) : Ideal (AZ I_Z) :=
  Ideal.map (toAZ I_Z).toRingHom (G.F q)

instance FZ_filtration (I_Z : Ideal G.Involutions) : Symbol.Filtration (FZ I_Z) where
  zero := by
    rw [FZ, Symbol.Filtration.zero (W := G.F)]
    exact Ideal.map_top (toAZ I_Z).toRingHom
  down {m n} hmn := Ideal.map_mono (Symbol.Filtration.down (W := G.F) hmn)
  mul m n := by
    rw [FZ, FZ, FZ, ← Ideal.map_mul]
    exact Ideal.map_mono (G.F_mul m n)

omit [Algebra.FiniteType K A] in
theorem mem_FZ_iff (I_Z : Ideal G.Involutions) (q : ℕ) (a : G.T) :
    toAZ I_Z a ∈ FZ I_Z q ↔ a ∈ G.F q ⊔ I_Z.comap G.evalT.toRingHom := by
  rw [FZ, Ideal.mem_map_iff_of_surjective (toAZ I_Z).toRingHom (toAZ_surjective I_Z)]
  constructor
  · rintro ⟨b, hb, hba⟩
    have hba' : toAZ I_Z b = toAZ I_Z a := hba
    have hsub : a - b ∈ I_Z.comap G.evalT.toRingHom := by
      rw [← ker_toAZ I_Z, RingHom.mem_ker]
      change toAZ I_Z (a - b) = 0
      rw [map_sub, hba', sub_self]
    rw [show a = b + (a - b) by ring]
    exact Submodule.add_mem_sup hb hsub
  · intro ha
    rw [Submodule.mem_sup] at ha
    rcases ha with ⟨b, hb, c, hc, rfl⟩
    refine ⟨b, hb, ?_⟩
    have hc0 : toAZ I_Z c = 0 := by
      rw [← ker_toAZ I_Z] at hc
      exact hc
    change toAZ I_Z b = toAZ I_Z (b + c)
    rw [map_add, hc0, add_zero]

/-- **Equation `eq:orbit-symbol` (Part 1):**
Under `hφ : IsSplitting G red φ`, for any radical ideal `I_Z : Ideal G.Involutions` whose
corresponding ideal `J_{Z₀} = (psiIdeal red φ I_Z) ∩ G.FirstExt` is homogeneous for
`G.extInternal`, the quotient filtration `FZ I_Z q` coincides identically with `A_Z ∩ n_Z^q`. -/
theorem FZ_eq_inter_nZ_pow (hφ : IsSplitting G red φ) {I_Z : Ideal G.Involutions}
    (hI : I_Z.IsRadical)
    (hJ_hom : ∀ x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom,
      ∀ q : ℕ, G.extInternal.proj (q : ℤ) x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom)
    (q : ℕ) (z : AZ I_Z) :
    z ∈ FZ I_Z q ↔ z.val ∈ (nZ I_Z) ^ q := by
  obtain ⟨a, rfl⟩ := toAZ_surjective I_Z z
  have hJeq : (psiIdeal red φ I_Z).comap (evalExt red).toRingHom =
      (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom :=
    psiIdeal_comap_evalExt red φ hI
  have hhom : ∀ x ∈ (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom,
      ∀ k : ℕ, G.extInternal.proj (k : ℤ) x ∈ (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom := by
    intro x hx k
    rw [← hJeq] at hx ⊢
    exact hJ_hom x hx k
  have hJrad : ((I_Z.comap G.evalT.toRingHom).comap φ.toRingHom).IsRadical := by
    rintro x ⟨n, hn⟩
    rw [Ideal.mem_comap, Ideal.mem_comap, map_pow, map_pow] at hn
    exact hI ⟨n, hn⟩
  constructor
  · intro hz
    rw [mem_FZ_iff, Submodule.mem_sup] at hz
    rcases hz with ⟨b, hb, c, hc, rfl⟩
    change Ideal.Quotient.mk I_Z (G.evalT (b + c)) ∈ (nZ I_Z) ^ q
    rw [map_add, map_add]
    have hc0 : Ideal.Quotient.mk I_Z (G.evalT c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hc
    rw [hc0, add_zero, nZ, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (IntrinsicOrder.evalT_mem_involutionMaximal_pow_of_mem_F hb)
  · intro hn
    suffices h : ∀ (m : ℕ) (a : G.T),
        Ideal.Quotient.mk I_Z (G.evalT a) ∈ (nZ I_Z) ^ m →
          a ∈ G.F m ⊔ I_Z.comap G.evalT.toRingHom by
      exact (mem_FZ_iff I_Z q a).mpr (h q a hn)
    intro m
    induction m with
    | zero =>
      intro a _
      rw [Symbol.Filtration.zero (W := G.F), top_sup_eq]
      exact Submodule.mem_top
    | succ k ih =>
      intro a ha
      have ha_k : a ∈ G.F k ⊔ I_Z.comap G.evalT.toRingHom :=
        ih a (Ideal.pow_le_pow_right (Nat.le_succ k) ha)
      rw [Submodule.mem_sup] at ha_k
      rcases ha_k with ⟨a', ha'F, j, hj, rfl⟩
      have ha'_n : Ideal.Quotient.mk I_Z (G.evalT a') ∈ (nZ I_Z) ^ (k + 1) := by
        have hj0 : Ideal.Quotient.mk I_Z (G.evalT j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
        simpa [map_add, hj0] using ha
      rw [nZ, ← Ideal.map_pow,
        Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at ha'_n
      rcases ha'_n with ⟨u, hu, hua'⟩
      let v : G.Involutions := G.evalT a' - u
      have hvI : v ∈ I_Z := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change Ideal.Quotient.mk I_Z (G.evalT a' - u) = 0
        rw [map_sub, hua', sub_self]
      have hv_nk : v ∈ (Highest.involutionMaximal G) ^ k := by
        have ha'k : G.evalT a' ∈ (Highest.involutionMaximal G) ^ k :=
          IntrinsicOrder.evalT_mem_involutionMaximal_pow_of_mem_F ha'F
        exact Ideal.sub_mem _ ha'k (Ideal.pow_le_pow_right (Nat.le_succ k) hu)
      obtain ⟨b, hb⟩ := evalT_sq_mem_range red v
      have hbJ : b ∈ I_Z.comap G.evalT.toRingHom := by
        change G.evalT b ∈ I_Z
        rw [hb]
        exact I_Z.pow_mem_of_mem hvI 2 (by decide)
      have hb_2k : b ∈ G.F (2 * k) := by
        rw [IntrinsicOrder.mem_F_iff_evalT_mem_involutionMaximal_pow red (2 * k) b, hb,
          pow_two, two_mul, pow_add]
        exact Ideal.mul_mem_mul hv_nk hv_nk
      let y : G.FirstExt := φ.symm b
      have hyJ : y ∈ (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom := by
        change φ (φ.symm b) ∈ I_Z.comap G.evalT.toRingHom
        rwa [AlgEquiv.apply_symm_apply]
      have hy_tail : y ∈ extTail G (2 * k) :=
        (hφ.mem_F_iff (2 * k) y).mp (by rwa [AlgEquiv.apply_symm_apply])
      let y2k : G.FirstExt := G.extInternal.proj ((2 * k : ℕ) : ℤ) y
      have hy2k_J : y2k ∈ (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom :=
        hhom y hyJ (2 * k)
      have hy_diff : y - y2k ∈ extTail G (2 * k + 1) := by
        intro r hr
        rw [map_sub]
        have hproj_y2k : G.extInternal.proj (r : ℤ) y2k =
            if (r : ℤ) = ((2 * k : ℕ) : ℤ) then y2k else 0 :=
          G.extInternal.on_pure (G.extInternal.homogeneous ((2 * k : ℕ) : ℤ) y) (r : ℤ)
        rw [hproj_y2k]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
        · rw [hy_tail r hlt, ite_eq_right (by omega), sub_zero]
        · rw [ite_eq_left rfl, sub_self]
      have hb_diff : b - φ y2k ∈ G.F (2 * k + 1) := by
        have h1 : φ (y - y2k) ∈ G.F (2 * k + 1) := (hφ.mem_F_iff (2 * k + 1) _).mpr hy_diff
        rwa [map_sub, AlgEquiv.apply_symm_apply] at h1
      have ha'2_b : a' ^ 2 - b ∈ G.F (2 * k + 1) := by
        rw [IntrinsicOrder.mem_F_iff_evalT_mem_involutionMaximal_pow red (2 * k + 1)]
        rw [map_sub, map_pow, hb]
        have h2I : (2 : G.Involutions) = 0 := two_eq_zero_of_algebra (K := K) G.Involutions
        have hsq_eq : (G.evalT a') ^ 2 - v ^ 2 = u ^ 2 := by
          have hdef : G.evalT a' = u + v := by simp [v]
          rw [hdef]
          have h1 : (u + v) ^ 2 - v ^ 2 = u ^ 2 + 2 * (u * v) := by ring
          rw [h1, h2I, zero_mul, add_zero]
        rw [hsq_eq]
        have hu2 : u ^ 2 ∈ (Highest.involutionMaximal G) ^ (2 * k + 2) := by
          rw [pow_two, show 2 * k + 2 = (k + 1) + (k + 1) by omega, pow_add]
          exact Ideal.mul_mem_mul hu hu
        exact Ideal.pow_le_pow_right (by omega) hu2
      let x : G.FirstExt := φ.symm a'
      have hx_tail : x ∈ extTail G k :=
        (hφ.mem_F_iff k x).mp (by rwa [AlgEquiv.apply_symm_apply])
      let xk : G.FirstExt := G.extInternal.proj (k : ℤ) x
      have hx_diff : x - xk ∈ extTail G (k + 1) := by
        intro r hr
        rw [map_sub]
        have hproj_xk : G.extInternal.proj (r : ℤ) xk =
            if (r : ℤ) = (k : ℤ) then xk else 0 :=
          G.extInternal.on_pure (G.extInternal.homogeneous (k : ℤ) x) (r : ℤ)
        rw [hproj_xk]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
        · rw [hx_tail r hlt, ite_eq_right (by omega), sub_zero]
        · rw [ite_eq_left rfl, sub_self]
      have ha'_diff : a' - φ xk ∈ G.F (k + 1) := by
        have h1 : φ (x - xk) ∈ G.F (k + 1) := (hφ.mem_F_iff (k + 1) _).mpr hx_diff
        rwa [map_sub, AlgEquiv.apply_symm_apply] at h1
      have ha'2_xk : a' ^ 2 - (φ xk) ^ 2 ∈ G.F (2 * k + 1) := by
        have h2T : (2 : G.T) = 0 := two_eq_zero_of_algebra (K := K) G.T
        have hsq : a' ^ 2 - (φ xk) ^ 2 = (a' - φ xk) ^ 2 := by
          have h1 : (a' - φ xk) ^ 2 = a' ^ 2 - 2 * (a' * φ xk) + (φ xk) ^ 2 := by ring
          have h2 : a' ^ 2 - (φ xk) ^ 2 = a' ^ 2 + (φ xk) ^ 2 - 2 * (φ xk) ^ 2 := by ring
          rw [h1, h2, h2T, zero_mul, zero_mul, sub_zero, sub_zero]
        rw [hsq, pow_two]
        exact Symbol.Filtration.down (W := G.F) (by omega : 2 * k + 1 ≤ (k + 1) + (k + 1))
          (Symbol.mul_mem (W := G.F) ha'_diff ha'_diff)
      have hphi_eq : φ (xk ^ 2 - y2k) ∈ G.F (2 * k + 1) := by
        rw [map_sub, map_pow]
        have hrew : (φ xk) ^ 2 - φ y2k = (a' ^ 2 - b) + (b - φ y2k) - (a' ^ 2 - (φ xk) ^ 2) := by
          ring
        rw [hrew]
        exact Ideal.sub_mem _ (Ideal.add_mem _ ha'2_b hb_diff) ha'2_xk
      have htail_diff : xk ^ 2 - y2k ∈ extTail G (2 * k + 1) :=
        (hφ.mem_F_iff (2 * k + 1) _).mp hphi_eq
      have hxk_sq_hom : xk ^ 2 ∈ G.extGrading.space ((2 * k : ℕ) : ℤ) := by
        rw [pow_two]
        have h1 := G.extInternal.multiply
          (G.extInternal.homogeneous (k : ℤ) x) (G.extInternal.homogeneous (k : ℤ) x)
        have hk2 : (k : ℤ) + (k : ℤ) = ((2 * k : ℕ) : ℤ) := by omega
        rwa [hk2] at h1
      have hdiff_hom : xk ^ 2 - y2k ∈ G.extGrading.space ((2 * k : ℕ) : ℤ) :=
        Submodule.sub_mem _ hxk_sq_hom (G.extInternal.homogeneous ((2 * k : ℕ) : ℤ) y)
      have hxk_eq : xk ^ 2 = y2k := by
        have h0 : G.extInternal.proj ((2 * k : ℕ) : ℤ) (xk ^ 2 - y2k) = 0 :=
          htail_diff (2 * k) (Nat.lt_succ_self (2 * k))
        rw [G.extInternal.on_pure hdiff_hom ((2 * k : ℕ) : ℤ), ite_eq_left rfl] at h0
        exact sub_eq_zero.mp h0
      have hxk_J : xk ∈ (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom :=
        hJrad ⟨2, hxk_eq.symm ▸ hy2k_J⟩
      have hphi_xk_J : φ xk ∈ I_Z.comap G.evalT.toRingHom := hxk_J
      rw [show a' + j = (a' - φ xk) + (φ xk + j) by ring]
      exact Submodule.add_mem_sup ha'_diff (Ideal.add_mem _ hphi_xk_J hj)

/-- The `ℕ`-grading on `AZ₀ red φ I_Z` induced by `G.extInternal` when `J_{Z₀}` is homogeneous. -/
def AZ₀NatGrading (φ : G.FirstExt ≃ₐ[K] G.T) {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical)
    (hJ_hom : ∀ x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom,
      ∀ q : ℕ, G.extInternal.proj (q : ℤ) x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom) :
    NatGrading K (AZ₀ red φ I_Z) :=
  ((firstExtNatGrading G).quotient ((I_Z.comap G.evalT.toRingHom).comap φ.toRingHom)
    (fun x hx q => by
      rw [← psiIdeal_comap_evalExt red φ hI] at hx ⊢
      exact hJ_hom x hx q)).transport (AZ₀EquivQuot red φ hI)

/-- Under `hφ : IsSplitting G red φ` and homogeneity of `J_{Z₀}`, the quotient filtration `FZ`
equals the `phiZ`-induced tail filtration of `AZ₀NatGrading`. -/
theorem FZ_eq_inducedFilt (hφ : IsSplitting G red φ) {I_Z : Ideal G.Involutions}
    (hI : I_Z.IsRadical)
    (hJ_hom : ∀ x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom,
      ∀ q : ℕ, G.extInternal.proj (q : ℤ) x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom)
    (q : ℕ) :
    FZ I_Z q = (AZ₀NatGrading red φ hI hJ_hom).inducedFilt (phiZ red φ hI) q := by
  ext z
  obtain ⟨a, rfl⟩ := toAZ_surjective I_Z z
  let x := φ.symm a
  have ha : a = φ x := (AlgEquiv.apply_symm_apply φ a).symm
  rw [ha, mem_FZ_iff]
  have hsymm : (phiZ red φ hI).symm (toAZ I_Z (φ x)) = toAZ₀ red φ I_Z x := by
    apply (phiZ red φ hI).injective
    rw [AlgEquiv.apply_symm_apply, phiZ_toAZ₀]
  rw [NatGrading.mem_inducedFilt_iff, hsymm, NatGrading.mem_tail_iff]
  have hJeq : (psiIdeal red φ I_Z).comap (evalExt red).toRingHom =
      (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom :=
    psiIdeal_comap_evalExt red φ hI
  have hproj_apply : ∀ j : ℕ,
      (AZ₀NatGrading red φ hI hJ_hom).proj j (toAZ₀ red φ I_Z x) =
        toAZ₀ red φ I_Z (G.extInternal.proj (j : ℤ) x) := by
    intro j
    have h1 : (AZ₀EquivQuot red φ hI).symm (toAZ₀ red φ I_Z x) =
        Ideal.Quotient.mk ((I_Z.comap G.evalT.toRingHom).comap φ.toRingHom) x := by
      apply (AZ₀EquivQuot red φ hI).injective
      rw [AlgEquiv.apply_symm_apply]; rfl
    change (AZ₀EquivQuot red φ hI)
      ((((firstExtNatGrading G).quotient ((I_Z.comap G.evalT.toRingHom).comap φ.toRingHom)
        (fun w hw k => by rw [← hJeq] at hw ⊢; exact hJ_hom w hw k)).proj j)
          ((AZ₀EquivQuot red φ hI).symm (toAZ₀ red φ I_Z x))) = _
    rw [h1]
    rfl
  constructor
  · intro hx j hj
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨b, hb, c, hc, hbc⟩
    have hxe : x = φ.symm b + φ.symm c := by
      apply φ.injective
      rw [map_add, φ.apply_symm_apply b, φ.apply_symm_apply c, hbc]
    have hbtail : φ.symm b ∈ extTail G q :=
      (hφ.mem_F_iff q _).mp (by rwa [AlgEquiv.apply_symm_apply])
    have hcJ : φ.symm c ∈ (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom := by
      change φ (φ.symm c) ∈ I_Z.comap G.evalT.toRingHom
      rwa [AlgEquiv.apply_symm_apply]
    have hcj : G.extInternal.proj (j : ℤ) (φ.symm c) ∈
        (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom := by
      rw [← hJeq] at hcJ ⊢
      exact hJ_hom _ hcJ j
    rw [hproj_apply, hxe, map_add, hbtail j hj, zero_add]
    rw [← ker_toAZ₀ red φ hI] at hcj
    exact hcj
  · intro htail
    let low : G.FirstExt := ∑ j ∈ Finset.range q, G.extInternal.proj (j : ℤ) x
    have hlow_J : low ∈ (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom := by
      refine Ideal.sum_mem _ fun j hj => ?_
      have hjq : j < q := Finset.mem_range.mp hj
      have hz := htail j hjq
      rw [hproj_apply] at hz
      rw [← ker_toAZ₀ red φ hI, RingHom.mem_ker]
      exact hz
    have hhigh : x - low ∈ extTail G q := by
      intro j hj
      rw [map_sub, map_sum, Finset.sum_eq_single j]
      · rw [G.extInternal.on_pure (G.extInternal.homogeneous (j : ℤ) x) (j : ℤ),
          ite_eq_left rfl, sub_self]
      · intro r _ hrj
        rw [G.extInternal.on_pure (G.extInternal.homogeneous (r : ℤ) x) (j : ℤ),
          ite_eq_right (by omega)]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hj)).elim
    have hF : φ (x - low) ∈ G.F q := (hφ.mem_F_iff q _).mpr hhigh
    rw [show φ x = φ (x - low) + φ low by rw [map_sub]; ring]
    exact Submodule.add_mem_sup hF hlow_J

/-- **Equation `eq:orbit-symbol` (Part 2):** `gr_F A_Z ≃ₐ[K] A_{Z₀}` for any radical `I_Z` with
`J_{Z₀}` homogeneous. -/
def grFZEquivAZ₀ (hφ : IsSplitting G red φ) {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical)
    (hJ_hom : ∀ x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom,
      ∀ q : ℕ, G.extInternal.proj (q : ℤ) x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom) :
    Symbol.Gr (FZ I_Z) ≃ₐ[K] AZ₀ red φ I_Z := by
  have heq : FZ I_Z = (AZ₀NatGrading red φ hI hJ_hom).inducedFilt (phiZ red φ hI) :=
    funext (FZ_eq_inducedFilt red hφ hI hJ_hom)
  have h1 : Symbol.Gr (FZ I_Z) ≃ₐ[K]
      Symbol.Gr ((AZ₀NatGrading red φ hI hJ_hom).inducedFilt (phiZ red φ hI)) := by
    let fwd : Symbol.Gr (FZ I_Z) →ₐ[K]
        Symbol.Gr ((AZ₀NatGrading red φ hI hJ_hom).inducedFilt (phiZ red φ hI)) :=
      { toRingHom := Symbol.mapGr (RingHom.id (AZ I_Z))
          (fun n a ha => by rw [← heq]; exact ha)
        commutes' := fun c => by
          rw [Symbol.gr_algebraMap, Symbol.gr_algebraMap]
          change Symbol.mapGr _ _ (Symbol.term _ 0 _ _) = _
          rw [Symbol.mapGr_term]; rfl }
    let bwd : Symbol.Gr ((AZ₀NatGrading red φ hI hJ_hom).inducedFilt (phiZ red φ hI)) →ₐ[K]
        Symbol.Gr (FZ I_Z) :=
      { toRingHom := Symbol.mapGr (RingHom.id (AZ I_Z))
          (fun n a ha => by rw [heq]; exact ha)
        commutes' := fun c => by
          rw [Symbol.gr_algebraMap, Symbol.gr_algebraMap]
          change Symbol.mapGr _ _ (Symbol.term _ 0 _ _) = _
          rw [Symbol.mapGr_term]; rfl }
    refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
    · apply AlgHom.ext; intro y
      induction y using Symbol.gr_induction _ with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, hu, hv]
      | hom n a ha =>
        change Symbol.mapGr _ _ (Symbol.mapGr _ _ (Symbol.term _ n a ha)) = _
        rw [Symbol.mapGr_term, Symbol.mapGr_term]; rfl
    · apply AlgHom.ext; intro y
      induction y using Symbol.gr_induction _ with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, hu, hv]
      | hom n a ha =>
        change Symbol.mapGr _ _ (Symbol.mapGr _ _ (Symbol.term _ n a ha)) = _
        rw [Symbol.mapGr_term, Symbol.mapGr_term]; rfl
  exact h1.trans ((AZ₀NatGrading red φ hI hJ_hom).grEquiv (phiZ red φ hI))

/-- **Constant Rees algebra on `Z` (`prop:tangent` + `eq:constant`):**
`Polynomial A_{Z₀} ≃ₐ[Polynomial K] Family.Rees K (FZ I_Z)`. -/
def constantReesZEquiv (hφ : IsSplitting G red φ) {I_Z : Ideal G.Involutions}
    (hI : I_Z.IsRadical)
    (hJ_hom : ∀ x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom,
      ∀ q : ℕ, G.extInternal.proj (q : ℤ) x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom) :
    letI := NatGrading.polyAlgebra K (AZ₀ red φ I_Z)
    Polynomial (AZ₀ red φ I_Z) ≃ₐ[Polynomial K] Family.Rees K (FZ I_Z) := by
  letI := NatGrading.polyAlgebra K (AZ₀ red φ I_Z)
  have heq : FZ I_Z = (AZ₀NatGrading red φ hI hJ_hom).inducedFilt (phiZ red φ hI) :=
    funext (FZ_eq_inducedFilt red hφ hI hJ_hom)
  let hpres : (Family.filtration K ((AZ₀NatGrading red φ hI hJ_hom).inducedFilt (phiZ red φ hI))).Preserves
      (Family.filtration K (FZ I_Z)) (AlgHom.id K (AZ I_Z)) :=
    fun m x hx => by change x ∈ FZ I_Z (-m).toNat; rw [heq]; exact hx
  let hpres_inv : (Family.filtration K (FZ I_Z)).Preserves
      (Family.filtration K ((AZ₀NatGrading red φ hI hJ_hom).inducedFilt (phiZ red φ hI)))
      (AlgHom.id K (AZ I_Z)) :=
    fun m x hx => by
      change x ∈ (AZ₀NatGrading red φ hI hJ_hom).inducedFilt (phiZ red φ hI) (-m).toNat
      rw [← heq]; exact hx
  let reesId : Family.Rees K ((AZ₀NatGrading red φ hI hJ_hom).inducedFilt (phiZ red φ hI)) ≃ₐ[Polynomial K]
      Family.Rees K (FZ I_Z) :=
    AlgEquiv.ofAlgHom hpres.paramMap hpres_inv.paramMap
      (AlgHom.ext fun y => Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun i => by
        rw [AlgHom.comp_apply, AlgHom.id_apply, hpres.param_coeff, hpres_inv.param_coeff]; rfl)
      (AlgHom.ext fun y => Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun i => by
        rw [AlgHom.comp_apply, AlgHom.id_apply, hpres_inv.param_coeff, hpres.param_coeff]; rfl)
  exact ((AZ₀NatGrading red φ hI hJ_hom).constantReesEquiv (phiZ red φ hI)).trans reesId

/-- **Square-zero nilpotents in `gr_{n_Z} k[Z]` (`prop:tangent`):**
Every nilpotent element of `Symbol.Gr (Symbol.adic (nZ I_Z))` satisfies `x ^ 2 = 0`. -/
theorem tangentConeZ_nilpotent_sq_zero (hφ : IsSplitting G red φ) {I_Z : Ideal G.Involutions}
    (hI : I_Z.IsRadical)
    (hJ_hom : ∀ x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom,
      ∀ q : ℕ, G.extInternal.proj (q : ℤ) x ∈ (psiIdeal red φ I_Z).comap (evalExt red).toRingHom)
    {x : Symbol.Gr (Symbol.adic (nZ I_Z))} (hx : IsNilpotent x) :
    x ^ 2 = 0 := by
  have hsq : ∀ s : kZ I_Z, s ^ 2 ∈ Set.range (AZ I_Z).val.toRingHom := by
    intro s
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨a, ha⟩ := evalT_sq_mem_range red b
    refine ⟨toAZ I_Z a, ?_⟩
    change Ideal.Quotient.mk I_Z (G.evalT a) = (Ideal.Quotient.mk I_Z b) ^ 2
    rw [ha, map_pow]
  have hJrad : ((I_Z.comap G.evalT.toRingHom).comap φ.toRingHom).IsRadical := by
    rintro y ⟨n, hn⟩
    rw [Ideal.mem_comap, Ideal.mem_comap, map_pow, map_pow] at hn
    exact hI ⟨n, hn⟩
  have hredQuot : IsReduced (G.FirstExt ⧸ (I_Z.comap G.evalT.toRingHom).comap φ.toRingHom) :=
    ⟨fun y ⟨n, hn⟩ => by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJrad ⟨n, hn⟩)⟩
  have hredAZ₀ : IsReduced (AZ₀ red φ I_Z) :=
    ⟨fun y ⟨n, hn⟩ => (AZ₀EquivQuot red φ hI).symm.injective <| by
      rw [map_zero]
      exact (show IsNilpotent ((AZ₀EquivQuot red φ hI).symm y) from
        ⟨n, by rw [← map_pow, hn, map_zero]⟩).eq_zero⟩
  have hredGr : IsReduced (Symbol.Gr (FZ I_Z)) :=
    ⟨fun y ⟨n, hn⟩ => (grFZEquivAZ₀ red hφ hI hJ_hom).injective <| by
      rw [map_zero]
      exact (show IsNilpotent (grFZEquivAZ₀ red hφ hI hJ_hom y) from
        ⟨n, by rw [← map_pow, hn, map_zero]⟩).eq_zero⟩
  exact gr_nilpotent_sq_eq_zero (two_eq_zero_of_algebra (K := K) (kZ I_Z))
    (AZ I_Z).val.toRingHom (nZ I_Z) (FZ I_Z)
    hsq (FZ_eq_inter_nZ_pow red hφ hI hJ_hom) hredGr hx

end PropTangent

/-! ## Part 3: Proposition `prop:double` (`eq:bifiltration`, `eq:row`, double Rees algebra,
freeness, `z = 0` fiber, polynomial persistence, and instantiation on `G`) -/

section PropDouble

/-- Polynomial ring algebra structure induced by `Polynomial.mapRingHom (algebraMap R S)`. -/
@[instance_reducible]
def polyMapAlgebra (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    Algebra (Polynomial R) (Polynomial S) :=
  (Polynomial.mapRingHom (algebraMap R S)).toAlgebra

/-- The variable-swap ring homomorphism `Polynomial (Polynomial R) →+* Polynomial (Polynomial R)`
interchanging the outer variable `t` and the inner variable `z`. -/
def flipPolyHom (R : Type*) [CommRing R] : Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)

theorem flipPolyHom_C {R : Type*} [CommRing R] (p : Polynomial R) :
    flipPolyHom R (Polynomial.C p) = p.map Polynomial.C :=
  Polynomial.eval₂_C _ _

theorem flipPolyHom_X {R : Type*} [CommRing R] :
    flipPolyHom R Polynomial.X = Polynomial.C Polynomial.X :=
  Polynomial.eval₂_X _ _

theorem flipPolyHom_coeff_coeff {R : Type*} [CommRing R] (P : Polynomial (Polynomial R))
    (m n : ℕ) :
    ((flipPolyHom R P).coeff m).coeff n = (P.coeff n).coeff m := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_add, hP, hQ]
  | monomial k p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, flipPolyHom_C, flipPolyHom_X,
      ← map_pow, Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hkn : k = n
    · subst hkn; simp
    · rw [ite_eq_right hkn, ite_eq_right hkn, Polynomial.coeff_zero]

theorem flipPolyHom_involutive {R : Type*} [CommRing R] (P : Polynomial (Polynomial R)) :
    flipPolyHom R (flipPolyHom R P) = P := by
  ext n m
  rw [flipPolyHom_coeff_coeff, flipPolyHom_coeff_coeff]

/-- An increasing multiplicative height filtration `W : ℕ → Submodule K A₀` compatible with
an `ℕ`-grading `gr : NatGrading K A₀` (`W m = ⨁_q (W m ∩ A₀_q)`). -/
structure HeightFiltration {K A₀ : Type} [Field K] [CommRing A₀] [Algebra K A₀]
    (gr : NatGrading K A₀) where
  W : ℕ → Submodule K A₀
  mono : Monotone W
  one_mem : (1 : A₀) ∈ W 0
  mul_mem : ∀ {m n x y}, x ∈ W m → y ∈ W n → x * y ∈ W (m + n)
  exhaustive : ∀ x : A₀, ∃ m, x ∈ W m
  compat : ∀ m q x, x ∈ W m → gr.proj q x ∈ W m

namespace HeightFiltration

variable {K A₀ A : Type} [Field K] [CommRing A₀] [Algebra K A₀] [CommRing A] [Algebra K A]
  {gr : NatGrading K A₀} (H : HeightFiltration gr)

/-- Previous height stage: `Wprev 0 = ⊥`, `Wprev (m + 1) = W m`. -/
def Wprev : ℕ → Submodule K A₀
  | 0 => ⊥
  | m + 1 => H.W m

theorem Wprev_le (m : ℕ) : H.Wprev m ≤ H.W m := by
  cases m with
  | zero => exact bot_le
  | succ m => exact H.mono (Nat.le_succ m)

theorem Wprev_compat (m q : ℕ) {x : A₀} (hx : x ∈ H.Wprev m) : gr.proj q x ∈ H.Wprev m := by
  cases m with
  | zero =>
    rw [Wprev, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  | succ m => exact H.compat m q x hx

/-- The transferred height filtration on `A` along `φ : A₀ ≃ₐ[K] A`. -/
def onTarget (φ : A₀ ≃ₐ[K] A) (m : ℕ) : Submodule K A :=
  (H.W m).comap φ.symm.toLinearMap

/-- Previous transferred height stage on `A`. -/
def onTargetPrev (φ : A₀ ≃ₐ[K] A) (m : ℕ) : Submodule K A :=
  (H.Wprev m).comap φ.symm.toLinearMap

theorem mem_onTarget_iff (φ : A₀ ≃ₐ[K] A) (m : ℕ) (a : A) :
    a ∈ H.onTarget φ m ↔ φ.symm a ∈ H.W m := Iff.rfl

theorem mem_onTargetPrev_iff (φ : A₀ ≃ₐ[K] A) (m : ℕ) (a : A) :
    a ∈ H.onTargetPrev φ m ↔ φ.symm a ∈ H.Wprev m := Iff.rfl

/-! ### Equation `eq:bifiltration`: `gr_F (W m) ≃ₗ[K] W m` -/

/-- The height-`m` submodule of `gr_F A`, spanned by symbols of elements of `W_m A`. -/
def grFHeight (φ : A₀ ≃ₐ[K] A) (m : ℕ) : Submodule K (Symbol.Gr (gr.inducedFilt φ)) :=
  (H.W m).comap (gr.grEquiv φ).toLinearMap

theorem mem_grFHeight_iff (φ : A₀ ≃ₐ[K] A) (m : ℕ) (z : Symbol.Gr (gr.inducedFilt φ)) :
    z ∈ H.grFHeight φ m ↔
      ∀ q : ℕ, ∃ (a : A) (ha : a ∈ gr.inducedFilt φ q),
        a ∈ H.onTarget φ m ∧
        Symbol.proj (gr.inducedFilt φ) q z = Symbol.term (gr.inducedFilt φ) q a ha := by
  have hproj_comm : ∀ (q : ℕ) (w : Symbol.Gr (gr.inducedFilt φ)),
      gr.proj q (gr.grEquiv φ w) = gr.grEquiv φ (Symbol.proj (gr.inducedFilt φ) q w) := by
    intro q w
    induction w using Symbol.gr_induction (gr.inducedFilt φ) with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | hom n a ha =>
      rw [gr.grEquiv_term, Symbol.proj_term, gr.proj_idem]
      split_ifs with hqn
      · subst hqn; exact (gr.grEquiv_term φ q a ha).symm
      · rw [map_zero]
  constructor
  · intro hz q
    let x := gr.proj q (gr.grEquiv φ z)
    have hxW : x ∈ H.W m := H.compat m q _ hz
    have hmem : φ x ∈ gr.inducedFilt φ q := by
      rw [gr.apply_mem_inducedFilt_iff]
      intro j hj
      rw [gr.proj_idem, ite_eq_right (ne_of_lt hj)]
    refine ⟨φ x, hmem, ?_, ?_⟩
    · rw [H.mem_onTarget_iff, AlgEquiv.symm_apply_apply]; exact hxW
    · apply (gr.grEquiv φ).injective
      rw [← hproj_comm q z, gr.grEquiv_term, AlgEquiv.symm_apply_apply]
      change x = gr.proj q x
      rw [gr.proj_idem, ite_eq_left rfl]
  · intro hall
    obtain ⟨S, hS⟩ := gr.decompose (gr.grEquiv φ z)
    change gr.grEquiv φ z ∈ H.W m
    rw [← hS]
    refine Submodule.sum_mem _ fun q _ => ?_
    obtain ⟨a, ha, haW, hproj⟩ := hall q
    rw [hproj_comm q z, hproj, gr.grEquiv_term]
    exact H.compat m q _ haW

/-- **Equation `eq:bifiltration` (`prop:double`):**
`gr_F (W_m A) ≃ₗ[K] W_m A₀`. -/
def bifiltrationEquiv (φ : A₀ ≃ₐ[K] A) (m : ℕ) : H.grFHeight φ m ≃ₗ[K] H.W m :=
  LinearEquiv.ofBijective
    ({ toFun := fun z => ⟨gr.grEquiv φ z.val, z.property⟩
       map_add' := fun x y => Subtype.ext (map_add _ _ _)
       map_smul' := fun c x => Subtype.ext (map_smul _ _ _) } : H.grFHeight φ m →ₗ[K] H.W m)
    ⟨fun x y h => Subtype.ext ((gr.grEquiv φ).injective (congrArg Subtype.val h)),
     fun y => ⟨⟨(gr.grEquiv φ).symm y.val, by
        change gr.grEquiv φ ((gr.grEquiv φ).symm y.val) ∈ H.W m
        rw [AlgEquiv.apply_symm_apply]; exact y.property⟩,
      Subtype.ext (AlgEquiv.apply_symm_apply _ _)⟩⟩

/-- Degree-`q` graded piece of **`eq:bifiltration`**:
`(F^q A ∩ W_m A) / (F^{q+1} A ∩ W_m A) ≃ₗ[K] W_m A₀ ∩ (A₀)_q`. -/
def bifiltrationDegEquiv (φ : A₀ ≃ₐ[K] A) (m q : ℕ) :
    let S : Submodule K A := (gr.inducedFilt φ q).restrictScalars K ⊓ H.onTarget φ m
    let T : Submodule K S :=
      ((gr.inducedFilt φ (q + 1)).restrictScalars K ⊓ H.onTarget φ m).comap S.subtype
    (S ⧸ T) ≃ₗ[K] ↥(H.W m ⊓ gr.degSpace q) := by
  intro S T
  let f : S →ₗ[K] ↥(H.W m ⊓ gr.degSpace q) :=
    { toFun := fun x =>
        ⟨gr.proj q (φ.symm x.val),
          ⟨H.compat m q _ x.property.2, gr.proj_mem_degSpace q _⟩⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp) }
  have hker : LinearMap.ker f = T := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change gr.proj q (φ.symm x.val) = 0 ↔
      x.val ∈ gr.inducedFilt φ (q + 1) ∧ x.val ∈ H.onTarget φ m
    constructor
    · intro h0
      refine ⟨fun j hj => ?_, x.property.2⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact x.property.1 j hlt
      · exact h0
    · intro hx
      exact hx.1 q (Nat.lt_succ_self q)
  have hsurj : Function.Surjective f := by
    intro y
    have hyq : gr.proj q y.val = y.val := (gr.mem_degSpace_iff q y.val).mp y.property.2
    have hmemF : φ y.val ∈ gr.inducedFilt φ q := by
      rw [gr.apply_mem_inducedFilt_iff]
      intro j hj
      rw [← hyq, gr.proj_idem, ite_eq_right (ne_of_lt hj)]
    have hmemW : φ y.val ∈ H.onTarget φ m := by
      rw [H.mem_onTarget_iff, AlgEquiv.symm_apply_apply]
      exact y.property.1
    refine ⟨⟨φ y.val, ⟨hmemF, hmemW⟩⟩, Subtype.ext ?_⟩
    change gr.proj q (φ.symm (φ y.val)) = y.val
    rw [AlgEquiv.symm_apply_apply, hyq]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective f hsurj)

/-! ### Equation `eq:row`: `(F^q ∩ W m) / (F^q ∩ W (m-1))` -/

/-- The height quotient `W_m A₀ / W_{m-1} A₀`. -/
abbrev heightQuot (m : ℕ) : Type :=
  H.W m ⧸ (H.Wprev m).comap (H.W m).subtype

/-- The degree-`j` projection induced on `W_m A₀ / W_{m-1} A₀` by `H.compat`. -/
def heightQuotProj (m j : ℕ) : H.heightQuot m →ₗ[K] H.heightQuot m :=
  let lift : H.W m →ₗ[K] H.W m :=
    { toFun := fun x => ⟨gr.proj j x.val, H.compat m j x.val x.property⟩
      map_add' := fun x y => Subtype.ext (map_add (gr.proj j) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (gr.proj j) c x.val) }
  Submodule.liftQ ((H.Wprev m).comap (H.W m).subtype)
    ((Submodule.mkQ ((H.Wprev m).comap (H.W m).subtype)).comp lift)
    (fun _ hx => (Submodule.Quotient.mk_eq_zero _).mpr (H.Wprev_compat m j hx))

theorem heightQuotProj_mk (m j : ℕ) (x : H.W m) :
    H.heightQuotProj m j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨gr.proj j x.val, H.compat m j x.val x.property⟩ := rfl

/-- The `deg ≥ q` submodule of `W_m A₀ / W_{m-1} A₀`. -/
def rowDegGe (q m : ℕ) : Submodule K (H.heightQuot m) where
  carrier := {y | ∀ j < q, H.heightQuotProj m j y = 0}
  zero_mem' j _ := map_zero _
  add_mem' {x y} hx hy j hj := by rw [map_add, hx j hj, hy j hj, add_zero]
  smul_mem' c x hx j hj := by rw [map_smul, hx j hj, smul_zero]

/-- **Equation `eq:row` (`prop:double`):**
`(F^q A ∩ W_m A) / (F^q A ∩ W_{m-1} A) ≃ₗ[K] (W_m A₀ / W_{m-1} A₀)_{deg ≥ q}`. -/
def rowEquiv (φ : A₀ ≃ₐ[K] A) (q m : ℕ) :
    let S : Submodule K A := (gr.inducedFilt φ q).restrictScalars K ⊓ H.onTarget φ m
    let T : Submodule K S :=
      ((gr.inducedFilt φ q).restrictScalars K ⊓ H.onTargetPrev φ m).comap S.subtype
    (S ⧸ T) ≃ₗ[K] H.rowDegGe q m := by
  intro S T
  let f : S →ₗ[K] H.rowDegGe q m :=
    { toFun := fun a =>
        ⟨Submodule.Quotient.mk (⟨φ.symm a.val, a.property.2⟩ : H.W m), fun j hj => by
          rw [H.heightQuotProj_mk, Submodule.Quotient.mk_eq_zero]
          change gr.proj j (φ.symm a.val) ∈ H.Wprev m
          have h0 : gr.proj j (φ.symm a.val) = 0 := a.property.1 j hj
          rw [h0]
          exact Submodule.zero_mem _⟩
      map_add' := fun x y => Subtype.ext (by
        change Submodule.Quotient.mk (p := (H.Wprev m).comap (H.W m).subtype)
            (⟨φ.symm (x.val + y.val), (x + y).property.2⟩ : H.W m) =
          Submodule.Quotient.mk (⟨φ.symm x.val, x.property.2⟩ : H.W m) +
          Submodule.Quotient.mk (⟨φ.symm y.val, y.property.2⟩ : H.W m)
        rw [← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add φ.symm x.val y.val)))
      map_smul' := fun c x => Subtype.ext (by
        change Submodule.Quotient.mk (p := (H.Wprev m).comap (H.W m).subtype)
            (⟨φ.symm (c • x.val), (c • x).property.2⟩ : H.W m) =
          c • Submodule.Quotient.mk (⟨φ.symm x.val, x.property.2⟩ : H.W m)
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (map_smul φ.symm c x.val))) }
  have hker : LinearMap.ker f = T := by
    ext a
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change Submodule.Quotient.mk (p := (H.Wprev m).comap (H.W m).subtype)
        ⟨φ.symm a.val, a.property.2⟩ = 0 ↔
      a.val ∈ gr.inducedFilt φ q ∧ a.val ∈ H.onTargetPrev φ m
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨a.property.1, h⟩, fun h => h.2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let low : A₀ := ∑ j ∈ Finset.range q, gr.proj j x.val
    have hlow_prev : low ∈ H.Wprev m := by
      refine Submodule.sum_mem _ fun j hj => ?_
      have h0 := hy j (Finset.mem_range.mp hj)
      rw [H.heightQuotProj_mk, Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    have hlow_W : low ∈ H.W m := H.Wprev_le m hlow_prev
    let x' : A₀ := x.val - low
    have hx'W : x' ∈ H.W m := Submodule.sub_mem _ x.property hlow_W
    have hx'tail : x' ∈ gr.tail q := by
      intro j hj
      change gr.proj j (x.val - ∑ r ∈ Finset.range q, gr.proj r x.val) = 0
      rw [map_sub, map_sum, Finset.sum_eq_single j]
      · rw [gr.proj_idem, ite_eq_left rfl, sub_self]
      · intro r _ hrj; rw [gr.proj_idem, ite_eq_right (Ne.symm hrj)]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hj)).elim
    have hmemF : φ x' ∈ gr.inducedFilt φ q := (gr.apply_mem_inducedFilt_iff φ q x').mpr hx'tail
    have hmemW : φ x' ∈ H.onTarget φ m := by
      rw [H.mem_onTarget_iff, AlgEquiv.symm_apply_apply]; exact hx'W
    refine ⟨⟨φ x', ⟨hmemF, hmemW⟩⟩, Subtype.ext ?_⟩
    change Submodule.Quotient.mk (p := (H.Wprev m).comap (H.W m).subtype)
        ⟨φ.symm (φ x'), hmemW⟩ = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    change φ.symm (φ x') - x.val ∈ H.Wprev m
    rw [AlgEquiv.symm_apply_apply]
    have heq : x' - x.val = -low := by simp [x']
    rw [heq]
    exact Submodule.neg_mem _ hlow_prev
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective f hsurj)

/-! ### Height Rees algebra `⨁_{m ≥ 0} W_m A₀ z^m`, double Rees algebra `B`, and `B ≃ (heightRees)[t]` -/

/-- Helper ring equivalence `Polynomial R ≃+* Polynomial S` induced by `e : R ≃+* S`. -/
def polyMapRingEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Polynomial R ≃+* Polynomial S where
  toFun := Polynomial.mapRingHom e.toRingHom
  invFun := Polynomial.mapRingHom e.symm.toRingHom
  left_inv p := by
    change (p.map e.toRingHom).map e.symm.toRingHom = p
    rw [Polynomial.map_map]
    exact (congrArg (fun f => p.map f) (RingHom.ext fun x => e.symm_apply_apply x)).trans
      Polynomial.map_id
  right_inv q := by
    change (q.map e.symm.toRingHom).map e.toRingHom = q
    rw [Polynomial.map_map]
    exact (congrArg (fun f => q.map f) (RingHom.ext fun x => e.apply_symm_apply x)).trans
      Polynomial.map_id
  map_mul' := map_mul (Polynomial.mapRingHom e.toRingHom)
  map_add' := map_add (Polynomial.mapRingHom e.toRingHom)

/-- The height Rees algebra `⨁_{m ≥ 0} W_m A₀ · z^m ⊆ A₀[z]` as a `K`-subalgebra. -/
def heightRees : Subalgebra K (Polynomial A₀) where
  carrier := {p | ∀ m : ℕ, p.coeff m ∈ H.W m}
  mul_mem' {p q} hp hq m := by
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun ij hij => ?_
    rw [← Finset.mem_antidiagonal.mp hij]
    exact H.mul_mem (hp ij.1) (hq ij.2)
  add_mem' {p q} hp hq m := by
    rw [Polynomial.coeff_add]
    exact Submodule.add_mem _ (hp m) (hq m)
  algebraMap_mem' c m := by
    change (Polynomial.C (algebraMap K A₀ c)).coeff m ∈ H.W m
    rw [Polynomial.coeff_C]
    split_ifs
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (H.mono (Nat.zero_le m) H.one_mem)
    · exact Submodule.zero_mem _

/-- The `K[z]`-algebra structure on `H.heightRees` sending `p(z) ↦ p.map (algebraMap K A₀)`. -/
@[instance_reducible]
def heightReesPolyAlgebra : Algebra (Polynomial K) H.heightRees :=
  ({ toFun := fun p => ⟨p.map (algebraMap K A₀), fun m => by
        rw [Polynomial.coeff_map, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (H.mono (Nat.zero_le m) H.one_mem)⟩
     map_one' := Subtype.ext (Polynomial.map_one (algebraMap K A₀))
     map_mul' := fun _ _ => Subtype.ext (Polynomial.map_mul (algebraMap K A₀))
     map_zero' := Subtype.ext (Polynomial.map_zero (algebraMap K A₀))
     map_add' := fun _ _ => Subtype.ext (Polynomial.map_add (algebraMap K A₀)) } :
    Polynomial K →+* H.heightRees).toAlgebra

theorem heightReesPolyAlgebra_algebraMap_val (p : Polynomial K) :
    letI := H.heightReesPolyAlgebra
    (algebraMap (Polynomial K) H.heightRees p).val = p.map (algebraMap K A₀) := rfl

/-- The height parameter `z ∈ heightRees H`. -/
def zHeight : H.heightRees :=
  ⟨Polynomial.X, fun m => by
    rw [Polynomial.coeff_X]
    split_ifs with hm
    · subst hm; exact H.mono (Nat.zero_le 1) H.one_mem
    · exact Submodule.zero_mem _⟩

/-- The coefficientwise height filtration on `Family.Rees K (gr.inducedFilt φ)`. -/
def reesHeight (φ : A₀ ≃ₐ[K] A) (m : ℕ) :
    Submodule K (Family.Rees K (gr.inducedFilt φ)) where
  carrier := {y | ∀ i : ℤ, y.val.coeff i ∈ H.onTarget φ m}
  zero_mem' i := by
    change (0 : AddMonoidAlgebra A ℤ).coeff i ∈ _
    simp
  add_mem' {x y} hx hy i := by
    change (x.val + y.val).coeff i ∈ _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hx i) (hy i)
  smul_mem' c x hx i := by
    change (c • x.val).coeff i ∈ _
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    exact Submodule.smul_mem _ c (hx i)

theorem reesHeight_one (φ : A₀ ≃ₐ[K] A) :
    (1 : Family.Rees K (gr.inducedFilt φ)) ∈ H.reesHeight φ 0 := by
  intro i
  change (AddMonoidAlgebra.single (0 : ℤ) (1 : A)).coeff i ∈ H.onTarget φ 0
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · rw [H.mem_onTarget_iff, map_one]; exact H.one_mem
  · exact Submodule.zero_mem _

theorem reesHeight_t (φ : A₀ ≃ₐ[K] A) :
    Family.t K (gr.inducedFilt φ) ∈ H.reesHeight φ 0 := by
  intro i
  change (AddMonoidAlgebra.single (1 : ℤ) (1 : A)).coeff i ∈ H.onTarget φ 0
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · rw [H.mem_onTarget_iff, map_one]; exact H.one_mem
  · exact Submodule.zero_mem _

theorem reesHeight_mul (φ : A₀ ≃ₐ[K] A) {m n : ℕ}
    {x y : Family.Rees K (gr.inducedFilt φ)}
    (hx : x ∈ H.reesHeight φ m) (hy : y ∈ H.reesHeight φ n) :
    x * y ∈ H.reesHeight φ (m + n) := by
  intro i
  change (x.val * y.val).coeff i ∈ H.onTarget φ (m + n)
  rw [AddMonoidAlgebra.coeff_mul]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  dsimp only
  split_ifs
  · rw [H.mem_onTarget_iff, map_mul]
    exact H.mul_mem (hx a) (hy b)
  · exact Submodule.zero_mem _

/-- Exact compatibility of `gr.constantReesEquiv φ` with the coefficientwise height filtration:
`constantReesEquiv φ p ∈ reesHeight H φ m` iff every `t^n`-coefficient of `p` lies in `H.W m`. -/
theorem constantReesEquiv_mem_reesHeight_iff (φ : A₀ ≃ₐ[K] A) (m : ℕ) (p : Polynomial A₀) :
    gr.constantReesEquiv φ p ∈ H.reesHeight φ m ↔ ∀ n : ℕ, p.coeff n ∈ H.W m := by
  constructor
  · intro hp n
    obtain ⟨S, hS⟩ := gr.decompose (p.coeff n)
    rw [← hS]
    refine Submodule.sum_mem _ fun q _ => ?_
    have hi : φ.symm ((gr.constantReesEquiv φ p).val.coeff ((n : ℤ) - (q : ℤ))) ∈ H.W m :=
      hp ((n : ℤ) - (q : ℤ))
    have hproj : gr.proj q (φ.symm ((gr.constantReesEquiv φ p).val.coeff ((n : ℤ) - (q : ℤ)))) ∈
        H.W m := H.compat m q _ hi
    rw [gr.constantReesEquiv_coeff, map_sum, map_sum] at hproj
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n] at hproj
      · have hdiff : (n : ℤ) - ((n : ℤ) - (q : ℤ)) = (q : ℤ) := by ring
        rw [hdiff, ite_eq_left (Int.natCast_nonneg q), Int.toNat_natCast,
          AlgEquiv.symm_apply_apply, gr.proj_idem, ite_eq_left rfl] at hproj
        exact hproj
      · intro k _ hkn
        split_ifs with hnn
        · rw [AlgEquiv.symm_apply_apply, gr.proj_idem, ite_eq_right (by omega)]
        · rw [map_zero, map_zero]
      · intro hnot; exact (hnot hn).elim
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
      exact Submodule.zero_mem _
  · intro hp i
    rw [H.mem_onTarget_iff, gr.constantReesEquiv_coeff, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    split_ifs
    · rw [AlgEquiv.symm_apply_apply]
      exact H.compat m _ _ (hp k)
    · rw [map_zero]; exact Submodule.zero_mem _

/-- The `K[z][t]`-algebra structure on `Polynomial (Family.Rees K (gr.inducedFilt φ))`
sending `C p(z)` to `p(z)` and `X` (`t`) to `C (Family.t)`. -/
@[instance_reducible]
def doubleReesAmbientAlgebra (gr : NatGrading K A₀) (φ : A₀ ≃ₐ[K] A) :
    Algebra (Polynomial (Polynomial K)) (Polynomial (Family.Rees K (gr.inducedFilt φ))) :=
  (Polynomial.eval₂RingHom
    (Polynomial.mapRingHom (algebraMap K (Family.Rees K (gr.inducedFilt φ))))
    (Polynomial.C (Family.t K (gr.inducedFilt φ)))).toAlgebra

/-- The **double Rees algebra** `B = ⨁_{m ≥ 0} W_m (Rees(A, F)) · z^m` (`prop:double`) as a
`K`-subalgebra of `Polynomial (Family.Rees K (gr.inducedFilt φ))`. -/
def doubleRees (φ : A₀ ≃ₐ[K] A) :
    Subalgebra K (Polynomial (Family.Rees K (gr.inducedFilt φ))) where
  carrier := {P | ∀ m : ℕ, P.coeff m ∈ H.reesHeight φ m}
  mul_mem' {P Q} hP hQ m := by
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun ij hij => ?_
    rw [← Finset.mem_antidiagonal.mp hij]
    exact H.reesHeight_mul φ (hP ij.1) (hQ ij.2)
  add_mem' {P Q} hP hQ m := by
    rw [Polynomial.coeff_add]
    exact Submodule.add_mem _ (hP m) (hQ m)
  algebraMap_mem' c m := by
    change (Polynomial.C (algebraMap K (Family.Rees K (gr.inducedFilt φ)) c)).coeff m ∈
      H.reesHeight φ m
    rw [Polynomial.coeff_C]
    split_ifs
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (fun i => H.mono (Nat.zero_le m) (H.reesHeight_one φ i))
    · exact Submodule.zero_mem _

/-- The `CommRing` instance on `H.doubleRees φ` (avoiding `Subalgebra.toSemiring` vs
`AddMonoidAlgebra.commRing` transparency mismatch in `Polynomial (Family.Rees ...)`). -/
@[instance_reducible]
instance doubleReesCommRing (φ : A₀ ≃ₐ[K] A) : CommRing (H.doubleRees φ) :=
  @Subalgebra.toCommRing K (Polynomial (Family.Rees K (gr.inducedFilt φ))) _
    (@AddMonoidAlgebra.commRing (Family.Rees K (gr.inducedFilt φ)) ℕ
      (Family.Rees K (gr.inducedFilt φ)).toCommRing _)
    AddMonoidAlgebra.algebra (H.doubleRees φ)

/-- The `K[z][t]`-algebra structure on `H.doubleRees φ` sending `C p(z) ↦ p(z)` and
`X` (`t`) `↦ C (Family.t)`. -/
@[instance_reducible]
def doubleReesPolyPolyAlgebra (φ : A₀ ≃ₐ[K] A) :
    Algebra (Polynomial (Polynomial K)) (H.doubleRees φ) :=
  let toAmb : Polynomial (Polynomial K) →+* Polynomial (Family.Rees K (gr.inducedFilt φ)) :=
    Polynomial.eval₂RingHom
      (Polynomial.mapRingHom (algebraMap K (Family.Rees K (gr.inducedFilt φ))))
      (Polynomial.C (Family.t K (gr.inducedFilt φ)))
  have hmem : ∀ P : Polynomial (Polynomial K), toAmb P ∈ H.doubleRees φ := by
    intro P
    have htn : ∀ n : ℕ, (Family.t K (gr.inducedFilt φ)) ^ n ∈ H.reesHeight φ 0 := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact H.reesHeight_one φ
      | succ k ih =>
        rw [pow_succ, ← Nat.zero_add 0]
        exact H.reesHeight_mul φ ih (H.reesHeight_t φ)
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      intro m
      rw [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (h₁ m) (h₂ m)
    | monomial n p =>
      intro m
      have hval : toAmb (Polynomial.monomial n p) =
          p.map (algebraMap K (Family.Rees K (gr.inducedFilt φ))) *
            Polynomial.C ((Family.t K (gr.inducedFilt φ)) ^ n) := by
        change Polynomial.eval₂ _ _ (Polynomial.monomial n p) = _
        rw [Polynomial.eval₂_monomial, map_pow]; rfl
      rw [hval, Polynomial.coeff_mul_C, Polynomial.coeff_map]
      have hsc : algebraMap K (Family.Rees K (gr.inducedFilt φ)) (p.coeff m) ∈
          H.reesHeight φ m := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (fun i => H.mono (Nat.zero_le m) (H.reesHeight_one φ i))
      simpa only [add_zero] using H.reesHeight_mul φ hsc (htn n)
  ({ toFun := fun P => ⟨toAmb P, hmem P⟩
     map_one' := Subtype.ext (map_one toAmb)
     map_mul' := fun P Q => Subtype.ext (map_mul toAmb P Q)
     map_zero' := Subtype.ext (map_zero toAmb)
     map_add' := fun P Q => Subtype.ext (map_add toAmb P Q) } :
    Polynomial (Polynomial K) →+* H.doubleRees φ).toAlgebra

/-- The `K[t]`-algebra structure on `H.doubleRees φ` (restriction of `K[z][t]` to `t`). -/
@[instance_reducible]
def doubleReesPolyTAlgebra (φ : A₀ ≃ₐ[K] A) :
    Algebra (Polynomial K) (H.doubleRees φ) :=
  letI := H.doubleReesPolyPolyAlgebra φ
  ((algebraMap (Polynomial (Polynomial K)) (H.doubleRees φ)).comp
    (Polynomial.mapRingHom (algebraMap K (Polynomial K)))).toAlgebra

/-- The height parameter `z ∈ doubleRees H φ`. -/
def zDouble (φ : A₀ ≃ₐ[K] A) : H.doubleRees φ :=
  ⟨Polynomial.X, fun m => by
    rw [Polynomial.coeff_X]
    split_ifs with hm
    · subst hm; exact fun i => H.mono (Nat.zero_le 1) (H.reesHeight_one φ i)
    · exact Submodule.zero_mem _⟩

/-- **Proposition `prop:double` (Double Rees Isomorphism):**
Explicit `K[z][t]`-algebra isomorphism `Polynomial (heightRees H) ≃ₐ[K[z][t]] doubleRees H φ`
identifying `⨁_{m ≥ 0} W_m (Rees(A, F)) z^m` with `(⨁_{m ≥ 0} W_m A₀ z^m)[t]`. -/
def doubleReesEquiv (φ : A₀ ≃ₐ[K] A) :
    letI := H.heightReesPolyAlgebra
    letI := polyMapAlgebra (Polynomial K) H.heightRees
    letI := H.doubleReesPolyPolyAlgebra φ
    Polynomial H.heightRees ≃ₐ[Polynomial (Polynomial K)] H.doubleRees φ := by
  letI := H.heightReesPolyAlgebra
  letI := polyMapAlgebra (Polynomial K) H.heightRees
  letI := H.doubleReesPolyPolyAlgebra φ
  letI := polyMapAlgebra K A₀
  let incl : Polynomial H.heightRees →+* Polynomial (Polynomial A₀) :=
    Polynomial.mapRingHom H.heightRees.val.toRingHom
  let mapRees : Polynomial (Polynomial A₀) →+* Polynomial (Family.Rees K (gr.inducedFilt φ)) :=
    Polynomial.mapRingHom (gr.constantReesEquiv φ).toRingHom
  let fwdRing : Polynomial H.heightRees →+* Polynomial (Family.Rees K (gr.inducedFilt φ)) :=
    mapRees.comp ((flipPolyHom A₀).comp incl)
  have hfwd_mem : ∀ P : Polynomial H.heightRees, fwdRing P ∈ H.doubleRees φ := by
    intro P m
    change ((flipPolyHom A₀ (incl P)).map (gr.constantReesEquiv φ).toRingHom).coeff m ∈
      H.reesHeight φ m
    rw [Polynomial.coeff_map]
    change gr.constantReesEquiv φ ((flipPolyHom A₀ (incl P)).coeff m) ∈ H.reesHeight φ m
    rw [H.constantReesEquiv_mem_reesHeight_iff]
    intro n
    rw [flipPolyHom_coeff_coeff]
    change ((P.map H.heightRees.val.toRingHom).coeff n).coeff m ∈ H.W m
    rw [Polynomial.coeff_map]
    exact (P.coeff n).property m
  let fwd : Polynomial H.heightRees →ₐ[Polynomial (Polynomial K)] H.doubleRees φ :=
    { toFun := fun P => ⟨fwdRing P, hfwd_mem P⟩
      map_one' := Subtype.ext (map_one fwdRing)
      map_mul' := fun P Q => Subtype.ext (map_mul fwdRing P Q)
      map_zero' := Subtype.ext (map_zero fwdRing)
      map_add' := fun P Q => Subtype.ext (map_add fwdRing P Q)
      commutes' := fun Q => by
        apply Subtype.ext
        induction Q using Polynomial.induction_on' with
        | add Q₁ Q₂ h₁ h₂ =>
          change fwdRing (algebraMap _ _ (Q₁ + Q₂)) = (algebraMap _ _ (Q₁ + Q₂) : H.doubleRees φ).val
          rw [map_add, map_add, map_add, Subalgebra.coe_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | monomial n p =>
          have hlhs : fwdRing (algebraMap (Polynomial (Polynomial K)) (Polynomial H.heightRees)
              (Polynomial.monomial n p)) =
              (p.map (algebraMap K (Family.Rees K (gr.inducedFilt φ)))) *
                Polynomial.C ((Family.t K (gr.inducedFilt φ)) ^ n) := by
            have h1 : algebraMap (Polynomial (Polynomial K)) (Polynomial H.heightRees)
                (Polynomial.monomial n p) =
                Polynomial.monomial n (algebraMap (Polynomial K) H.heightRees p) := by
              change (Polynomial.monomial n p).map _ = _
              rw [Polynomial.map_monomial]
            rw [h1]
            change mapRees (flipPolyHom A₀ (incl (Polynomial.monomial n _))) = _
            have h2 : incl (Polynomial.monomial n (algebraMap (Polynomial K) H.heightRees p)) =
                Polynomial.monomial n (p.map (algebraMap K A₀)) := by
              change (Polynomial.monomial n _).map _ = _
              rw [Polynomial.map_monomial]
              exact congrArg (Polynomial.monomial n) (H.heightReesPolyAlgebra_algebraMap_val p)
            rw [h2, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              flipPolyHom_C, flipPolyHom_X, map_mul, map_pow]
            have hC : mapRees (Polynomial.C Polynomial.X) =
                Polynomial.C (Family.t K (gr.inducedFilt φ)) := by
              change (Polynomial.C Polynomial.X).map _ = _
              rw [Polynomial.map_C]
              exact congrArg Polynomial.C (gr.constantReesEquiv_X φ)
            rw [hC, ← map_pow]
            congr 1
            change ((p.map (algebraMap K A₀)).map Polynomial.C).map
              (gr.constantReesEquiv φ).toRingHom = _
            rw [Polynomial.map_map, Polynomial.map_map]
            refine congrArg (fun f => p.map f) (RingHom.ext fun c => ?_)
            change gr.constantReesEquiv φ (Polynomial.C (algebraMap K A₀ c)) =
              algebraMap K (Family.Rees K (gr.inducedFilt φ)) c
            rw [gr.constantReesEquiv_C, (gr.toReesBase φ).commutes]
          have hrhs : (algebraMap (Polynomial (Polynomial K)) (H.doubleRees φ)
              (Polynomial.monomial n p)).val =
              (p.map (algebraMap K (Family.Rees K (gr.inducedFilt φ)))) *
                Polynomial.C ((Family.t K (gr.inducedFilt φ)) ^ n) := by
            change Polynomial.eval₂ _ _ (Polynomial.monomial n p) = _
            rw [Polynomial.eval₂_monomial, map_pow]; rfl
          exact hlhs.trans hrhs.symm }
  have hbi : Function.Bijective fwd := by
    constructor
    · intro P₁ P₂ hP
      have hval := congrArg Subtype.val hP
      ext n m
      have h1 := congrArg (fun R : Polynomial (Family.Rees K (gr.inducedFilt φ)) => R.coeff m) hval
      change ((flipPolyHom A₀ (incl P₁)).map (gr.constantReesEquiv φ).toRingHom).coeff m =
        ((flipPolyHom A₀ (incl P₂)).map (gr.constantReesEquiv φ).toRingHom).coeff m at h1
      rw [Polynomial.coeff_map, Polynomial.coeff_map] at h1
      have h2 := congrArg (fun q : Polynomial A₀ => q.coeff n)
        ((gr.constantReesEquiv φ).injective h1)
      rw [flipPolyHom_coeff_coeff, flipPolyHom_coeff_coeff] at h2
      change ((P₁.map H.heightRees.val.toRingHom).coeff n).coeff m =
        ((P₂.map H.heightRees.val.toRingHom).coeff n).coeff m at h2
      rw [Polynomial.coeff_map, Polynomial.coeff_map] at h2
      exact h2
    · intro Y
      let Q : Polynomial (Polynomial A₀) :=
        flipPolyHom A₀ (Y.val.map (gr.constantReesEquiv φ).symm.toRingHom)
      have hQmem : ∀ n : ℕ, Q.coeff n ∈ H.heightRees := by
        intro n m
        rw [flipPolyHom_coeff_coeff, Polynomial.coeff_map]
        have hYm : Y.val.coeff m ∈ H.reesHeight φ m := Y.property m
        have hYeq : gr.constantReesEquiv φ ((gr.constantReesEquiv φ).symm (Y.val.coeff m)) ∈
            H.reesHeight φ m := by
          rw [AlgEquiv.apply_symm_apply]; exact hYm
        exact (H.constantReesEquiv_mem_reesHeight_iff φ m _).mp hYeq n
      let P : Polynomial H.heightRees :=
        ∑ n ∈ Q.support, Polynomial.monomial n ⟨Q.coeff n, hQmem n⟩
      have hinclP : incl P = Q := by
        have hmap : incl P = ∑ k ∈ Q.support, Polynomial.monomial k (Q.coeff k) := by
          change (∑ k ∈ Q.support, Polynomial.monomial k (⟨Q.coeff k, hQmem k⟩ : H.heightRees)).map
            H.heightRees.val.toRingHom = _
          rw [Polynomial.map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.map_monomial]; rfl
        rw [hmap, ← Q.as_sum_support]
      refine ⟨P, Subtype.ext ?_⟩
      change mapRees (flipPolyHom A₀ (incl P)) = Y.val
      rw [hinclP, flipPolyHom_involutive]
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
      change ((Y.val.map (gr.constantReesEquiv φ).symm.toRingHom).map
        (gr.constantReesEquiv φ).toRingHom).coeff m = Y.val.coeff m
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      exact AlgEquiv.apply_symm_apply _ _
  exact AlgEquiv.ofBijective fwd hbi

theorem doubleReesEquiv_C_zHeight (φ : A₀ ≃ₐ[K] A) :
    letI := H.heightReesPolyAlgebra
    letI := polyMapAlgebra (Polynomial K) H.heightRees
    letI := H.doubleReesPolyPolyAlgebra φ
    H.doubleReesEquiv φ (Polynomial.C H.zHeight) = H.zDouble φ := by
  apply Subtype.ext
  change ((flipPolyHom A₀ ((Polynomial.C H.zHeight).map H.heightRees.val.toRingHom)).map
    (gr.constantReesEquiv φ).toRingHom) = Polynomial.X
  rw [Polynomial.map_C]
  change (flipPolyHom A₀ (Polynomial.C Polynomial.X)).map (gr.constantReesEquiv φ).toRingHom =
    Polynomial.X
  rw [flipPolyHom_C, Polynomial.map_X, Polynomial.map_X]

/-! ### Freeness over `K[z][t]` via a height-adapted basis -/

/-- The height Rees algebra `heightRees H` is free over `Polynomial K` via a height-adapted
`K`-basis of `A₀`. -/
theorem heightRees_free :
    letI := H.heightReesPolyAlgebra
    Module.Free (Polynomial K) H.heightRees := by
  classical
  let _ := H.heightReesPolyAlgebra
  let I : ℕ → Type := fun m => ↥(Module.Basis.ofVectorSpaceIndex K (H.heightQuot m))
  let bQ : ∀ m, Module.Basis (I m) K (H.heightQuot m) :=
    fun m => Module.Basis.ofVectorSpace K (H.heightQuot m)
  let mkQ (m : ℕ) : H.W m →ₗ[K] H.heightQuot m :=
    Submodule.mkQ ((H.Wprev m).comap (H.W m).subtype)
  have hlift : ∀ (m : ℕ) (i : I m), ∃ w : H.W m, mkQ m w = bQ m i :=
    fun m i => Submodule.Quotient.mk_surjective _ (bQ m i)
  let v : ∀ (m : ℕ), I m → H.W m := fun m i => (hlift m i).choose
  have hv_mk : ∀ (m : ℕ) (i : I m), mkQ m (v m i) = bQ m i :=
    fun m i => (hlift m i).choose_spec
  have hv_span : ∀ (M : ℕ) (x : A₀), x ∈ H.W M →
      x ∈ Submodule.span K {a : A₀ | ∃ (m : ℕ) (_ : m ≤ M) (i : I m), (v m i).val = a} := by
    intro M
    induction M with
    | zero =>
      intro x hx
      let q : H.heightQuot 0 := mkQ 0 ⟨x, hx⟩
      have hrep : Finsupp.linearCombination K (bQ 0) ((bQ 0).repr q) = q :=
        (bQ 0).linearCombination_repr q
      let c := (bQ 0).repr q
      let s := c.support
      have hmk : mkQ 0 (⟨x, hx⟩ - ∑ i ∈ s, c i • v 0 i) = 0 := by
        rw [map_sub, map_sum, sub_eq_zero]
        change q = ∑ i ∈ s, mkQ 0 (c i • v 0 i)
        conv_lhs => rw [← hrep]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hv_mk]
      have hdiff : x - ∑ i ∈ s, c i • (v 0 i).val ∈ H.Wprev 0 := by
        have hmem := (Submodule.Quotient.mk_eq_zero ((H.Wprev 0).comap (H.W 0).subtype)).mp hmk
        simpa only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
          Submodule.coe_sum, SetLike.val_smul] using hmem
      rw [Wprev, Submodule.mem_bot, sub_eq_zero] at hdiff
      rw [hdiff]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, le_rfl, i, rfl⟩)
    | succ M ih =>
      intro x hx
      let q : H.heightQuot (M + 1) := mkQ (M + 1) ⟨x, hx⟩
      have hrep : Finsupp.linearCombination K (bQ (M + 1)) ((bQ (M + 1)).repr q) = q :=
        (bQ (M + 1)).linearCombination_repr q
      let c := (bQ (M + 1)).repr q
      let s := c.support
      have hmk : mkQ (M + 1) (⟨x, hx⟩ - ∑ i ∈ s, c i • v (M + 1) i) = 0 := by
        rw [map_sub, map_sum, sub_eq_zero]
        change q = ∑ i ∈ s, mkQ (M + 1) (c i • v (M + 1) i)
        conv_lhs => rw [← hrep]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hv_mk]
      have hdiff : x - ∑ i ∈ s, c i • (v (M + 1) i).val ∈ H.W M := by
        have hmem := (Submodule.Quotient.mk_eq_zero
          ((H.Wprev (M + 1)).comap (H.W (M + 1)).subtype)).mp hmk
        simpa only [Wprev, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
          Submodule.coe_sum, SetLike.val_smul] using hmem
      have hlo := Submodule.span_mono (R := K)
        (s := {a : A₀ | ∃ (m : ℕ) (_ : m ≤ M) (i : I m), (v m i).val = a})
        (t := {a : A₀ | ∃ (m : ℕ) (_ : m ≤ M + 1) (i : I m), (v m i).val = a})
        (fun a ⟨m, hm, i, ha⟩ => ⟨m, Nat.le_succ_of_le hm, i, ha⟩) (ih _ hdiff)
      have hhi : ∑ i ∈ s, c i • (v (M + 1) i).val ∈
          Submodule.span K {a : A₀ | ∃ (m : ℕ) (_ : m ≤ M + 1) (i : I m), (v m i).val = a} :=
        Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨M + 1, le_rfl, i, rfl⟩)
      rw [show x = (x - ∑ i ∈ s, c i • (v (M + 1) i).val) + ∑ i ∈ s, c i • (v (M + 1) i).val by ring]
      exact Submodule.add_mem _ hlo hhi
  have hv_top_zero : ∀ (M : ℕ) (s : Finset (Σ m : ℕ, I m)) (c : (Σ m : ℕ, I m) → K),
      (∀ p ∈ s, p.1 = M) →
      (∑ p ∈ s, c p • (v p.1 p.2).val) ∈ H.Wprev M →
      ∀ p ∈ s, c p = 0 := by
    intro M s c hs hprev
    let g : I M → K := fun i => if (⟨M, i⟩ : Σ m, I m) ∈ s then c ⟨M, i⟩ else 0
    let u : Finset (I M) :=
      s.attach.image fun (r : {p : Σ m : ℕ, I m // p ∈ s}) => (hs r.1 r.2) ▸ r.1.2
    have hW : (∑ i ∈ u, g i • v M i : H.W M).val = ∑ p ∈ s, c p • (v p.1 p.2).val := by
      rw [Submodule.coe_sum]
      symm
      rw [← Finset.sum_attach s]
      refine Finset.sum_bij (fun r _ => (hs r.1 r.2) ▸ r.1.2)
        (fun r hr => Finset.mem_image.mpr ⟨r, hr, rfl⟩)
        (fun r₁ _ r₂ _ heq => by
          apply Subtype.ext
          rcases r₁ with ⟨⟨m₁, i₁⟩, hm₁⟩
          rcases r₂ with ⟨⟨m₂, i₂⟩, hm₂⟩
          have h1 : m₁ = M := hs ⟨m₁, i₁⟩ hm₁
          have h2 : m₂ = M := hs ⟨m₂, i₂⟩ hm₂
          subst m₁; subst m₂
          dsimp only at heq; subst heq; rfl)
        (fun i hi => by
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
          exact ⟨r, hr, rfl⟩)
        (fun r _ => by
          rcases r with ⟨⟨m, i⟩, hm⟩
          have h1 : m = M := hs ⟨m, i⟩ hm
          subst m
          simp only [g, ite_eq_left hm, SetLike.val_smul])
    have hq0 : mkQ M (∑ i ∈ u, g i • v M i) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change (∑ i ∈ u, g i • v M i : H.W M).val ∈ H.Wprev M
      rw [hW]; exact hprev
    have hsum_u : ∑ i ∈ u, g i • bQ M i = 0 := by
      rw [map_sum] at hq0
      rw [← hq0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hv_mk]
    have hg0 := (linearIndependent_iff'.mp (bQ M).linearIndependent) u g hsum_u
    intro p hp
    rcases p with ⟨m, i⟩
    have hm : m = M := hs ⟨m, i⟩ hp
    subst m
    have hi : i ∈ u := Finset.mem_image.mpr ⟨⟨⟨M, i⟩, hp⟩, Finset.mem_attach _ _, rfl⟩
    simpa only [g, ite_eq_left hp] using hg0 i hi
  have hv_indep : ∀ (M : ℕ) (s : Finset (Σ m : ℕ, I m)) (c : (Σ m : ℕ, I m) → K),
      (∀ p ∈ s, p.1 ≤ M) →
      ∑ p ∈ s, c p • (v p.1 p.2).val = 0 →
      ∀ p ∈ s, c p = 0 := by
    intro M
    induction M with
    | zero =>
      intro s c hs hsum
      refine hv_top_zero 0 s c (fun p hp => Nat.eq_zero_of_le_zero (hs p hp)) ?_
      rw [hsum]; exact Submodule.zero_mem _
    | succ M ih =>
      intro s c hs hsum
      let sEq := s.filter (fun p => p.1 = M + 1)
      let sLt := s.filter (fun p => p.1 ≠ M + 1)
      have hsplit : ∑ p ∈ sEq, c p • (v p.1 p.2).val + ∑ p ∈ sLt, c p • (v p.1 p.2).val = 0 := by
        rw [Finset.sum_filter_add_sum_filter_not]; exact hsum
      have hLt_mem : ∑ p ∈ sLt, c p • (v p.1 p.2).val ∈ H.W M := by
        refine Submodule.sum_mem _ fun p hp => ?_
        have hp_le : p.1 ≤ M := by
          have h1 := hs p (Finset.mem_filter.mp hp).1
          have h2 := (Finset.mem_filter.mp hp).2
          omega
        exact Submodule.smul_mem _ _ (H.mono hp_le (v p.1 p.2).property)
      have hEq_prev : ∑ p ∈ sEq, c p • (v p.1 p.2).val ∈ H.Wprev (M + 1) := by
        rw [eq_neg_of_add_eq_zero_left hsplit]
        exact Submodule.neg_mem _ hLt_mem
      have hEq_zero : ∀ p ∈ sEq, c p = 0 :=
        hv_top_zero (M + 1) sEq c (fun p hp => (Finset.mem_filter.mp hp).2) hEq_prev
      have hLt_sum : ∑ p ∈ sLt, c p • (v p.1 p.2).val = 0 := by
        have hEq_sum : ∑ p ∈ sEq, c p • (v p.1 p.2).val = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [hEq_zero p hp, zero_smul]
        rwa [hEq_sum, zero_add] at hsplit
      have hLt_zero : ∀ p ∈ sLt, c p = 0 :=
        ih sLt c (fun p hp => by
          have h1 := hs p (Finset.mem_filter.mp hp).1
          have h2 := (Finset.mem_filter.mp hp).2
          omega) hLt_sum
      intro p hp
      by_cases hpm : p.1 = M + 1
      · exact hEq_zero p (Finset.mem_filter.mpr ⟨hp, hpm⟩)
      · exact hLt_zero p (Finset.mem_filter.mpr ⟨hp, hpm⟩)
  let e : (Σ m : ℕ, I m) → H.heightRees := fun p =>
    ⟨Polynomial.monomial p.1 (v p.1 p.2).val, fun m => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with hm
      · subst hm; exact (v p.1 p.2).property
      · exact Submodule.zero_mem _⟩
  have hli : LinearIndependent (Polynomial K) e := by
    rw [linearIndependent_iff']
    intro s q hsum p hp
    ext k
    rw [Polynomial.coeff_zero]
    let M := p.1 + k
    have hcoeff : ∑ r ∈ s, (if r.1 ≤ M then (q r).coeff (M - r.1) else 0) • (v r.1 r.2).val = 0 := by
      have hM := congrArg (fun R : H.heightRees => R.val.coeff M) hsum
      have hval_sum : (∑ r ∈ s, q r • e r : H.heightRees).val = ∑ r ∈ s, (q r • e r).val :=
        NatGrading.subalgebra_coe_finset_sum H.heightRees s (fun r => q r • e r)
      rw [hval_sum, NatGrading.coeff_finset_sum] at hM
      change ∑ r ∈ s, ((q r • e r).val).coeff M = 0 at hM
      rw [← hM]
      refine Finset.sum_congr rfl fun r _ => ?_
      conv_rhs => rw [Algebra.smul_def, Subalgebra.coe_mul, H.heightReesPolyAlgebra_algebraMap_val]
      change _ = ((q r).map (algebraMap K A₀) * Polynomial.monomial r.1 (v r.1 r.2).val).coeff M
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X_pow']
      split_ifs with hr
      · rw [Polynomial.coeff_map, Algebra.smul_def, mul_comm]
      · rw [mul_zero, zero_smul]
    let sLe := s.filter (fun r => r.1 ≤ M)
    have hsumLe : ∑ r ∈ sLe, (q r).coeff (M - r.1) • (v r.1 r.2).val = 0 := by
      rw [← hcoeff, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    have hres := hv_indep M sLe (fun r => (q r).coeff (M - r.1))
      (fun r hr => (Finset.mem_filter.mp hr).2) hsumLe p
      (Finset.mem_filter.mpr ⟨hp, Nat.le_add_right p.1 k⟩)
    simpa only [M, Nat.add_sub_cancel_left] using hres
  have hspan : ⊤ ≤ Submodule.span (Polynomial K) (Set.range e) := by
    intro P _
    have hP : P = ∑ M ∈ P.val.support,
        (⟨Polynomial.monomial M (P.val.coeff M), fun m => by
          rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          split_ifs with hm
          · subst hm; exact P.property M
          · exact Submodule.zero_mem _⟩ : H.heightRees) := by
      apply Subtype.ext
      rw [NatGrading.subalgebra_coe_finset_sum]
      exact P.val.as_sum_support
    rw [hP]
    refine Submodule.sum_mem _ fun M _ => ?_
    have hM := hv_span M (P.val.coeff M) (P.property M)
    have hsub : Submodule.span K {b : A₀ | ∃ (m : ℕ) (_ : m ≤ M) (i : I m), (v m i).val = b} ≤
        H.W M :=
      Submodule.span_le.mpr fun _ ⟨r, hr, i, hri⟩ => hri ▸ H.mono hr (v r i).property
    let mkMon : ∀ (a : A₀), a ∈ H.W M → H.heightRees := fun a ha =>
      ⟨Polynomial.monomial M a, fun m => by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with hm
        · subst hm; exact ha
        · exact Submodule.zero_mem _⟩
    have hmem : ∀ (a : A₀) (ha : a ∈ Submodule.span K
        {b : A₀ | ∃ (m : ℕ) (_ : m ≤ M) (i : I m), (v m i).val = b}),
        mkMon a (hsub ha) ∈ Submodule.span (Polynomial K) (Set.range e) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem b hb =>
        rcases hb with ⟨m, hm, i, rfl⟩
        have heq : mkMon (v m i).val (hsub (Submodule.subset_span ⟨m, hm, i, rfl⟩)) =
            (Polynomial.X ^ (M - m) : Polynomial K) • e ⟨m, i⟩ := by
          apply Subtype.ext
          conv_rhs => rw [Algebra.smul_def, Subalgebra.coe_mul, H.heightReesPolyAlgebra_algebraMap_val]
          change Polynomial.monomial M (v m i).val =
            (Polynomial.X ^ (M - m) : Polynomial K).map (algebraMap K A₀) *
              Polynomial.monomial m (v m i).val
          rw [Polynomial.map_pow, Polynomial.map_X, ← Polynomial.C_mul_X_pow_eq_monomial,
            ← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add,
            Nat.sub_add_cancel hm]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, i⟩, rfl⟩)
      | zero =>
        have hz : mkMon 0 (hsub (Submodule.zero_mem _)) = 0 :=
          Subtype.ext (Polynomial.monomial_zero_right M)
        rw [hz]; exact Submodule.zero_mem _
      | add x y hx hy ihx ihy =>
        have hadd : mkMon (x + y) (hsub (Submodule.add_mem _ hx hy)) =
            mkMon x (hsub hx) + mkMon y (hsub hy) :=
          Subtype.ext (map_add (Polynomial.monomial M) x y)
        rw [hadd]
        exact Submodule.add_mem _ ihx ihy
      | smul c x hx ihx =>
        have hsmul : mkMon (c • x) (hsub (Submodule.smul_mem _ c hx)) =
            (Polynomial.C c : Polynomial K) • mkMon x (hsub hx) := by
          apply Subtype.ext
          conv_rhs => rw [Algebra.smul_def, Subalgebra.coe_mul, H.heightReesPolyAlgebra_algebraMap_val]
          change Polynomial.monomial M (c • x) =
            (Polynomial.C c : Polynomial K).map (algebraMap K A₀) * Polynomial.monomial M x
          rw [Polynomial.map_C, ← Polynomial.C_mul_X_pow_eq_monomial,
            ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, Algebra.smul_def]
        rw [hsmul]
        exact Submodule.smul_mem _ _ ihx
    exact hmem (P.val.coeff M) hM
  exact Module.Free.of_basis (Module.Basis.mk hli hspan)

/-- If `M` is a free `R`-module (and `R`-algebra), then `Polynomial M` is a free
`Polynomial R`-module. -/
theorem polynomial_free_of_free {R M : Type} [CommRing R] [CommRing M] [Algebra R M]
    (h : Module.Free R M) :
    letI := polyMapAlgebra R M
    Module.Free (Polynomial R) (Polynomial M) := by
  classical
  let _ := polyMapAlgebra R M
  let ι := Module.Free.ChooseBasisIndex R M
  let b : Module.Basis ι R M := Module.Free.chooseBasis R M
  let e : ι → Polynomial M := fun i => Polynomial.C (b i)
  have hli : LinearIndependent (Polynomial R) e := by
    rw [linearIndependent_iff']
    intro s q hsum i hi
    ext n
    rw [Polynomial.coeff_zero]
    have hn := congrArg (fun p : Polynomial M => p.coeff n) hsum
    rw [Polynomial.coeff_zero, NatGrading.coeff_finset_sum] at hn
    have hcoeff : ∑ j ∈ s, (q j).coeff n • b j = 0 := by
      rw [← hn]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (q j).coeff n • b j = ((q j).map (algebraMap R M) * Polynomial.C (b j)).coeff n
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def]
    exact (linearIndependent_iff'.mp b.linearIndependent) s (fun j => (q j).coeff n) hcoeff i hi
  have hspan : ⊤ ≤ Submodule.span (Polynomial R) (Set.range e) := by
    intro p _
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => exact Submodule.add_mem _ (h₁ trivial) (h₂ trivial)
    | monomial n m =>
      have hrep : Finsupp.linearCombination R b (b.repr m) = m := b.linearCombination_repr m
      rw [← hrep, Finsupp.linearCombination_apply, Finsupp.sum]
      have heq : Polynomial.monomial n (∑ i ∈ (b.repr m).support, b.repr m i • b i) =
          ∑ i ∈ (b.repr m).support, (Polynomial.monomial n (b.repr m i)) • e i := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change Polynomial.monomial n (b.repr m i • b i) =
          (Polynomial.monomial n (b.repr m i)).map (algebraMap R M) * Polynomial.C (b i)
        rw [Polynomial.map_monomial, Polynomial.monomial_mul_C, Algebra.smul_def]
      rw [heq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Module.Free.of_basis (Module.Basis.mk hli hspan)

/-- **Proposition `prop:double` (Freeness):**
`doubleRees H φ` is a free module over `K[z][t]`. -/
theorem doubleRees_free (φ : A₀ ≃ₐ[K] A) :
    letI := H.doubleReesPolyPolyAlgebra φ
    Module.Free (Polynomial (Polynomial K)) (H.doubleRees φ) := by
  let _ := H.heightReesPolyAlgebra
  let _ := polyMapAlgebra (Polynomial K) H.heightRees
  let _ := H.doubleReesPolyPolyAlgebra φ
  have hfree : Module.Free (Polynomial (Polynomial K)) (Polynomial H.heightRees) :=
    polynomial_free_of_free H.heightRees_free
  exact Module.Free.of_equiv (H.doubleReesEquiv φ).toLinearEquiv

/-! ### Setting `z = 0`: `doubleRees / (z) ≃ (gr_W A₀)[t]` (and shifted by `t^{-d}`) -/

/-- Extension of `H.W` to an `Increasing K A₀` filtration indexed by `ℤ`
(with `space i = ⊥` for `i < 0`). -/
def toIncreasing : Increasing K A₀ where
  space i := if 0 ≤ i then H.W i.toNat else ⊥
  one := by
    simp only [le_refl, ite_true, Int.toNat_zero]
    exact H.one_mem
  mul {i j x y} hx hy := by
    change x ∈ if 0 ≤ i then H.W i.toNat else ⊥ at hx
    change y ∈ if 0 ≤ j then H.W j.toNat else ⊥ at hy
    change x * y ∈ if 0 ≤ i + j then H.W (i + j).toNat else ⊥
    by_cases hi : 0 ≤ i
    · rw [ite_eq_left hi] at hx
      by_cases hj : 0 ≤ j
      · rw [ite_eq_left hj] at hy
        have hij : 0 ≤ i + j := by omega
        rw [ite_eq_left hij, show (i + j).toNat = i.toNat + j.toNat by omega]
        exact H.mul_mem hx hy
      · rw [ite_eq_right hj, Submodule.mem_bot] at hy
        rw [hy, mul_zero]; exact Submodule.zero_mem _
    · rw [ite_eq_right hi, Submodule.mem_bot] at hx
      rw [hx, zero_mul]; exact Submodule.zero_mem _
  mono i j hij x hx := by
    change x ∈ if 0 ≤ i then H.W i.toNat else ⊥ at hx
    change x ∈ if 0 ≤ j then H.W j.toNat else ⊥
    by_cases hi : 0 ≤ i
    · rw [ite_eq_left hi] at hx
      have hj : 0 ≤ j := le_trans hi hij
      rw [ite_eq_left hj]
      exact H.mono (by omega : i.toNat ≤ j.toNat) hx
    · rw [ite_eq_right hi, Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
  exhaustive x := by
    obtain ⟨m, hm⟩ := H.exhaustive x
    refine ⟨(m : ℤ), ?_⟩
    simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    exact hm

theorem toIncreasing_proj_mem (q : ℕ) (m : ℤ) {x : A₀} (hx : x ∈ H.toIncreasing.space m) :
    gr.proj q x ∈ H.toIncreasing.space m := by
  change x ∈ if 0 ≤ m then H.W m.toNat else ⊥ at hx
  change gr.proj q x ∈ if 0 ≤ m then H.W m.toNat else ⊥
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left hm] at hx ⊢; exact H.compat m.toNat q x hx
  · rw [ite_eq_right hm, Submodule.mem_bot] at hx
    rw [ite_eq_right hm, hx, map_zero]; exact Submodule.zero_mem _

/-- The associated height-graded algebra `gr_W A₀`. -/
abbrev grW : Type := H.toIncreasing.Gr

private theorem poly_to_laurent_coeff {R : Type*} [CommRing R] (p : Polynomial R) (i : ℤ) :
    (∑ m ∈ p.support, AddMonoidAlgebra.single (m : ℤ) (p.coeff m)).coeff i =
      if 0 ≤ i then p.coeff i.toNat else 0 := by
  rw [NatGrading.coeff_finset_sum]
  split_ifs with hi
  · by_cases hmem : i.toNat ∈ p.support
    · rw [Finset.sum_eq_single i.toNat]
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_left (Int.toNat_of_nonneg hi)]
      · intro m _ hm
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]
      · intro hnot; exact (hnot hmem).elim
    · rw [Polynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (fun h : (m : ℤ) = i => hmem (by
          have : m = i.toNat := by omega
          rwa [← this]))]
  · refine Finset.sum_eq_zero fun m _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]

/-- Quotienting `heightRees H` by `(z)` yields `gr_W A₀`. -/
def heightReesModZEquivGrW :
    (H.heightRees ⧸ Ideal.span ({H.zHeight} : Set H.heightRees)) ≃ₐ[K] H.grW := by
  let toRees : H.heightRees →ₐ[K] H.toIncreasing.rees :=
    { toFun := fun p =>
        ⟨∑ m ∈ p.val.support, AddMonoidAlgebra.single (m : ℤ) (p.val.coeff m), fun i => by
          rw [poly_to_laurent_coeff]
          by_cases hi : 0 ≤ i
          · rw [ite_eq_left hi]
            change p.val.coeff i.toNat ∈ if 0 ≤ i then H.W i.toNat else ⊥
            rw [ite_eq_left hi]; exact p.property i.toNat
          · rw [ite_eq_right hi]; exact Submodule.zero_mem _⟩
      map_one' := by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; ext i
        change (∑ m ∈ (1 : Polynomial A₀).support,
          AddMonoidAlgebra.single (m : ℤ) ((1 : Polynomial A₀).coeff m)).coeff i =
          (AddMonoidAlgebra.single (0 : ℤ) (1 : A₀)).coeff i
        rw [poly_to_laurent_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          Polynomial.coeff_one]
        split_ifs <;> first | omega | rfl
      map_mul' := fun p q => by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; ext i
        change (∑ m ∈ (p.val * q.val).support,
            AddMonoidAlgebra.single (m : ℤ) ((p.val * q.val).coeff m)).coeff i =
          ((∑ a ∈ p.val.support, AddMonoidAlgebra.single (a : ℤ) (p.val.coeff a)) *
            (∑ b ∈ q.val.support, AddMonoidAlgebra.single (b : ℤ) (q.val.coeff b))).coeff i
        rw [poly_to_laurent_coeff, Finset.sum_mul, NatGrading.coeff_finset_sum]
        simp_rw [Finset.mul_sum, NatGrading.coeff_finset_sum, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with hi
        · rw [AddMonoidAlgebra.coeff_mul]
          change ∑ a ∈ p.val.support, ∑ b ∈ q.val.support,
              (if a + b = i.toNat then p.val.coeff a * q.val.coeff b else 0) = _
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : (a : ℤ) + (b : ℤ) = i
          · rw [ite_eq_left hab, ite_eq_left (by omega : a + b = i.toNat)]
          · rw [ite_eq_right hab, ite_eq_right (by omega : a + b ≠ i.toNat)]
        · symm
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          exact ite_eq_right (by omega)
      map_zero' := by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; ext i; simp
      map_add' := fun p q => by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; ext i
        change (∑ m ∈ (p.val + q.val).support,
            AddMonoidAlgebra.single (m : ℤ) ((p.val + q.val).coeff m)).coeff i =
          ((∑ m ∈ p.val.support, AddMonoidAlgebra.single (m : ℤ) (p.val.coeff m)) +
            (∑ m ∈ q.val.support, AddMonoidAlgebra.single (m : ℤ) (q.val.coeff m))).coeff i
        rw [poly_to_laurent_coeff (p.val + q.val) i]
        conv_rhs =>
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            poly_to_laurent_coeff p.val i, poly_to_laurent_coeff q.val i]
        split_ifs
        · exact Polynomial.coeff_add p.val q.val i.toNat
        · rw [add_zero]
      commutes' := fun c => by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; ext i
        have halg : (algebraMap K H.toIncreasing.rees c).val =
            AddMonoidAlgebra.single (0 : ℤ) (algebraMap K A₀ c) := by
          rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul]
          change c • AddMonoidAlgebra.single (0 : ℤ) (1 : A₀) = _
          rw [AddMonoidAlgebra.smul_single, Algebra.smul_def, mul_one]
        change (∑ m ∈ (Polynomial.C (algebraMap K A₀ c)).support,
            AddMonoidAlgebra.single (m : ℤ) ((Polynomial.C (algebraMap K A₀ c)).coeff m)).coeff i =
          (algebraMap K H.toIncreasing.rees c).val.coeff i
        rw [poly_to_laurent_coeff, halg, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          Polynomial.coeff_C]
        split_ifs <;> first | omega | rfl }
  have htoRees_coeff : ∀ (p : H.heightRees) (i : ℤ),
      (toRees p).val.coeff i = if 0 ≤ i then p.val.coeff i.toNat else 0 := fun p i =>
    poly_to_laurent_coeff p.val i
  let f : H.heightRees →ₐ[K] H.grW := H.toIncreasing.proj.comp toRees
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨r, rfl⟩ := H.toIncreasing.proj_surjective y
    let S : Finset ℕ := (r.val.coeff.support.filter (fun i : ℤ => 0 ≤ i)).image Int.toNat
    let p : Polynomial A₀ := ∑ m ∈ S, Polynomial.monomial m (r.val.coeff (m : ℤ))
    have hp_coeff : ∀ m : ℕ, p.coeff m = r.val.coeff (m : ℤ) := by
      intro m
      change (∑ k ∈ S, Polynomial.monomial k (r.val.coeff (k : ℤ))).coeff m = r.val.coeff (m : ℤ)
      rw [NatGrading.coeff_finset_sum]
      simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hm : m ∈ S
      · rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; rw [ite_eq_right hkm]
        · intro hnot; exact (hnot hm).elim
      · have hz : r.val.coeff (m : ℤ) = 0 := by
          by_contra hne
          exact hm (Finset.mem_image.mpr ⟨(m : ℤ),
            Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, Int.natCast_nonneg m⟩,
            Int.toNat_natCast m⟩)
        rw [hz]
        exact Finset.sum_eq_zero fun k hk => ite_eq_right (fun h : k = m => hm (h ▸ hk))
    have hpmem : p ∈ H.heightRees := fun m => by
      rw [hp_coeff m]
      have hr := r.property (m : ℤ)
      simpa only [toIncreasing, Int.natCast_nonneg, ite_true, Int.toNat_natCast] using hr
    refine ⟨⟨p, hpmem⟩, congrArg H.toIncreasing.proj ?_⟩
    apply Subtype.ext; apply AddMonoidAlgebra.ext; ext i
    change (toRees ⟨p, hpmem⟩).val.coeff i = r.val.coeff i
    rw [htoRees_coeff]
    split_ifs with hi
    · rw [hp_coeff, Int.toNat_of_nonneg hi]
    · have hr := r.property i
      change r.val.coeff i ∈ if 0 ≤ i then H.W i.toNat else ⊥ at hr
      rw [ite_eq_right hi, Submodule.mem_bot] at hr
      exact hr.symm
  have hker : RingHom.ker f.toRingHom = Ideal.span ({H.zHeight} : Set H.heightRees) := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change H.toIncreasing.proj (toRees p) = 0 ↔ H.zHeight ∣ p
    rw [Increasing.proj, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hp
      have hp0 : p.val.coeff 0 = 0 := by
        have h0 := hp 0
        rw [htoRees_coeff p 0, ite_eq_left le_rfl, Int.toNat_zero] at h0
        change p.val.coeff 0 ∈ if (0 : ℤ) ≤ -1 then H.W (-1 : ℤ).toNat else ⊥ at h0
        rw [ite_eq_right (by omega), Submodule.mem_bot] at h0
        exact h0
      let q : Polynomial A₀ := p.val.divX
      have hqmem : q ∈ H.heightRees := fun m => by
        rw [Polynomial.coeff_divX]
        have hm := hp ((m + 1 : ℕ) : ℤ)
        rw [htoRees_coeff p ((m + 1 : ℕ) : ℤ), ite_eq_left (Int.natCast_nonneg _),
          Int.toNat_natCast] at hm
        change p.val.coeff (m + 1) ∈ if (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1 then _ else ⊥ at hm
        have hnn : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1 := by omega
        have hnat : (((m + 1 : ℕ) : ℤ) - 1).toNat = m := by omega
        rwa [ite_eq_left hnn, hnat] at hm
      refine ⟨⟨q, hqmem⟩, Subtype.ext ?_⟩
      change p.val = Polynomial.X * p.val.divX
      have hdiv := Polynomial.X_mul_divX_add p.val
      rw [hp0, map_zero, add_zero] at hdiv
      exact hdiv.symm
    · rintro ⟨q, rfl⟩ i
      rw [htoRees_coeff]
      split_ifs with hi
      · change (Polynomial.X * q.val).coeff i.toNat ∈ if 0 ≤ i - 1 then H.W (i - 1).toNat else ⊥
        cases hn : i.toNat with
        | zero =>
          have hi0 : i = 0 := by omega
          subst hi0
          rw [Polynomial.coeff_X_mul_zero]
          exact Submodule.zero_mem _
        | succ m =>
          rw [Polynomial.coeff_X_mul]
          have hnn : 0 ≤ i - 1 := by omega
          have hm : (i - 1).toNat = m := by omega
          rw [ite_eq_left hnn, hm]
          exact q.property m
      · exact Submodule.zero_mem _
  exact (Ideal.quotientEquivAlgOfEq K hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

/-- `Polynomial R ⧸ Ideal.map C I ≃ₐ[Polynomial K] Polynomial (R ⧸ I)`. -/
def polyQuotMapCEquiv {R : Type} [CommRing R] [Algebra K R] (I : Ideal R) :
    letI := polyMapAlgebra K R
    letI := polyMapAlgebra K (R ⧸ I)
    (Polynomial R ⧸ Ideal.map Polynomial.C I) ≃ₐ[Polynomial K] Polynomial (R ⧸ I) := by
  letI := polyMapAlgebra K R
  letI := polyMapAlgebra K (R ⧸ I)
  let f : Polynomial R →ₐ[Polynomial K] Polynomial (R ⧸ I) :=
    { toRingHom := Polynomial.mapRingHom (Ideal.Quotient.mk I)
      commutes' := fun p => by
        change (p.map (algebraMap K R)).map (Ideal.Quotient.mk I) = p.map (algebraMap K (R ⧸ I))
        rw [Polynomial.map_map]; rfl }
  have hsurj : Function.Surjective f :=
    Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f.toRingHom = Ideal.map Polynomial.C I := by
    ext p
    rw [RingHom.mem_ker]
    change p.map (Ideal.Quotient.mk I) = 0 ↔ p ∈ Ideal.map Polynomial.C I
    rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
    simp_rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hp
      rw [p.as_sum_support]
      refine Ideal.sum_mem _ fun n _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem Polynomial.C (hp n))
    · intro hp n
      have hle : Ideal.map Polynomial.C I ≤ RingHom.ker f.toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change (Polynomial.C r).map (Ideal.Quotient.mk I) = 0
        rw [Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
      have h0 : p.map (Ideal.Quotient.mk I) = 0 := hle hp
      have hc := congrArg (fun q : Polynomial (R ⧸ I) => q.coeff n) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at hc
      exact hc
  exact (Ideal.quotientEquivAlgOfEq (Polynomial K) hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

/-- **Proposition `prop:double` (`z = 0` specialization):**
Setting `z = 0` in the double Rees algebra `doubleRees H φ` yields `(gr_W A₀)[t]` as a
`Polynomial K`-algebra. -/
def doubleReesModZEquivPolyGrW (φ : A₀ ≃ₐ[K] A) :
    letI := polyMapAlgebra K H.grW
    letI := H.doubleReesPolyTAlgebra φ
    (H.doubleRees φ ⧸ Ideal.span ({H.zDouble φ} : Set (H.doubleRees φ))) ≃ₐ[Polynomial K]
      Polynomial H.grW := by
  letI := polyMapAlgebra K H.grW
  letI := H.doubleReesPolyTAlgebra φ
  let eDouble : Polynomial H.heightRees ≃+* H.doubleRees φ :=
    letI := H.heightReesPolyAlgebra
    letI := polyMapAlgebra (Polynomial K) H.heightRees
    letI := H.doubleReesPolyPolyAlgebra φ
    (H.doubleReesEquiv φ).toRingEquiv
  letI : Algebra (Polynomial K) (Polynomial H.heightRees) := polyMapAlgebra K H.heightRees
  let e_t : Polynomial H.heightRees ≃ₐ[Polynomial K] H.doubleRees φ :=
    { toRingEquiv := eDouble
      commutes' := fun p => by
        let _ := H.heightReesPolyAlgebra
        let _ := polyMapAlgebra (Polynomial K) H.heightRees
        let _ := H.doubleReesPolyPolyAlgebra φ
        have hleft : p.map (algebraMap K H.heightRees) =
            algebraMap (Polynomial (Polynomial K)) (Polynomial H.heightRees) (p.map Polynomial.C) := by
          change p.map (algebraMap K H.heightRees) =
            (p.map Polynomial.C).map (algebraMap (Polynomial K) H.heightRees)
          rw [Polynomial.map_map]
          refine congrArg (fun f => p.map f) (RingHom.ext fun c => Subtype.ext ?_)
          change Polynomial.C (algebraMap K A₀ c) = (Polynomial.C c).map (algebraMap K A₀)
          rw [Polynomial.map_C]
        change H.doubleReesEquiv φ (p.map (algebraMap K H.heightRees)) =
          algebraMap (Polynomial (Polynomial K)) (H.doubleRees φ) (p.map Polynomial.C)
        rw [hleft, AlgEquiv.commutes] }
  let qHom : H.heightRees →ₐ[K] H.grW :=
    H.heightReesModZEquivGrW.toAlgHom.comp
      (Ideal.Quotient.mkₐ K (Ideal.span ({H.zHeight} : Set H.heightRees)))
  have hqSurj : Function.Surjective qHom :=
    H.heightReesModZEquivGrW.surjective.comp (Ideal.Quotient.mkₐ_surjective K _)
  have hqKer : ∀ x : H.heightRees, qHom x = 0 ↔ x ∈ Ideal.span ({H.zHeight} : Set H.heightRees) := by
    intro x
    change H.heightReesModZEquivGrW (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [map_eq_zero_iff _ H.heightReesModZEquivGrW.injective, Ideal.Quotient.eq_zero_iff_mem]
  let polyQ : Polynomial H.heightRees →ₐ[Polynomial K] Polynomial H.grW :=
    { toRingHom := Polynomial.mapRingHom qHom.toRingHom
      commutes' := fun p => by
        change (p.map (algebraMap K H.heightRees)).map qHom.toRingHom =
          p.map (algebraMap K H.grW)
        rw [Polynomial.map_map]
        refine congrArg (fun f => p.map f) (RingHom.ext fun c => qHom.commutes c) }
  let f : H.doubleRees φ →ₐ[Polynomial K] Polynomial H.grW := polyQ.comp e_t.symm.toAlgHom
  have hsurj : Function.Surjective f :=
    (Polynomial.map_surjective qHom.toRingHom hqSurj).comp e_t.symm.surjective
  have hker : RingHom.ker f.toRingHom = Ideal.span ({H.zDouble φ} : Set (H.doubleRees φ)) := by
    ext y
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    have hz_eq : e_t (Polynomial.C H.zHeight) = H.zDouble φ := H.doubleReesEquiv_C_zHeight φ
    constructor
    · intro hy
      let P := e_t.symm y
      have hP0 : P.map qHom.toRingHom = 0 := hy
      have hPcoeff : ∀ n : ℕ, ∃ r : H.heightRees, P.coeff n = H.zHeight * r := fun n => by
        have hc := congrArg (fun q : Polynomial H.grW => q.coeff n) hP0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
        change qHom (P.coeff n) = 0 at hc
        rwa [hqKer, Ideal.mem_span_singleton] at hc
      choose r hr using hPcoeff
      let Q : Polynomial H.heightRees := ∑ n ∈ P.support, Polynomial.monomial n (r n)
      have hPQ : P = Polynomial.C H.zHeight * Q := by
        ext n
        rw [Polynomial.coeff_C_mul, NatGrading.coeff_finset_sum]
        simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases hn : n ∈ P.support
        · rw [Finset.sum_eq_single n]
          · rw [ite_eq_left rfl, hr n]
          · intro k _ hkn; rw [ite_eq_right hkn]
          · intro hnot; exact (hnot hn).elim
        · rw [Polynomial.notMem_support_iff.mp hn]
          have hsum0 : ∑ k ∈ P.support, (if k = n then r k else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => ite_eq_right (fun h : k = n => hn (h ▸ hk))
          rw [hsum0, mul_zero]
      refine ⟨e_t Q, ?_⟩
      rw [← hz_eq, ← map_mul, ← hPQ, AlgEquiv.apply_symm_apply]
    · rintro ⟨w, rfl⟩
      change polyQ (e_t.symm (H.zDouble φ * w)) = 0
      rw [map_mul, ← hz_eq, AlgEquiv.symm_apply_apply, map_mul]
      have hC0 : polyQ (Polynomial.C H.zHeight) = 0 := by
        change (Polynomial.C H.zHeight).map qHom.toRingHom = 0
        rw [Polynomial.map_C]
        change Polynomial.C (qHom H.zHeight) = 0
        rw [(hqKer H.zHeight).mpr (Ideal.subset_span rfl), map_zero]
      rw [hC0, zero_mul]
  exact (Ideal.quotientEquivAlgOfEq (Polynomial K) hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

private theorem laurent_proj_sum_coeff {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (f : R →ₗ[K] R) (r : AddMonoidAlgebra R ℤ) (j : ℤ) :
    (∑ i ∈ r.coeff.support, AddMonoidAlgebra.single i (f (r.coeff i))).coeff j =
      f (r.coeff j) := by
  rw [NatGrading.coeff_finset_sum]
  by_cases hj : j ∈ r.coeff.support
  · rw [Finset.sum_eq_single j]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl]
    · intro i _ hij; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hij]
    · intro hnot; exact (hnot hj).elim
  · rw [Finsupp.notMem_support_iff.mp hj, map_zero]
    exact Finset.sum_eq_zero fun i hi => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (fun h : i = j => hj (h ▸ hi))]

/-- The induced `ℕ`-grading on `gr_W A₀` coming from `H.compat`. -/
def grWNatGrading : NatGrading K H.grW := by
  let p_rees (q : ℕ) : H.toIncreasing.rees →ₗ[K] H.toIncreasing.rees :=
    { toFun := fun r =>
        ⟨∑ i ∈ r.val.coeff.support, AddMonoidAlgebra.single i (gr.proj q (r.val.coeff i)),
          fun j => by
            rw [laurent_proj_sum_coeff (gr.proj q)]
            exact H.toIncreasing_proj_mem q j (r.property j)⟩
      map_add' := fun r₁ r₂ => by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; ext j
        change (∑ i ∈ (r₁ + r₂).val.coeff.support,
            AddMonoidAlgebra.single i (gr.proj q ((r₁ + r₂).val.coeff i))).coeff j =
          ((∑ i ∈ r₁.val.coeff.support,
            AddMonoidAlgebra.single i (gr.proj q (r₁.val.coeff i))) +
           (∑ i ∈ r₂.val.coeff.support,
            AddMonoidAlgebra.single i (gr.proj q (r₂.val.coeff i)))).coeff j
        rw [laurent_proj_sum_coeff (gr.proj q), AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          laurent_proj_sum_coeff (gr.proj q), laurent_proj_sum_coeff (gr.proj q)]
        exact map_add (gr.proj q) _ _
      map_smul' := fun c r => by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; ext j
        change (∑ i ∈ (c • r).val.coeff.support,
            AddMonoidAlgebra.single i (gr.proj q ((c • r).val.coeff i))).coeff j =
          (c • ∑ i ∈ r.val.coeff.support,
            AddMonoidAlgebra.single i (gr.proj q (r.val.coeff i))).coeff j
        rw [laurent_proj_sum_coeff (gr.proj q), AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          laurent_proj_sum_coeff (gr.proj q)]
        exact map_smul (gr.proj q) c _ }
  have hp_coeff : ∀ (q : ℕ) (r : H.toIncreasing.rees) (j : ℤ),
      (p_rees q r).val.coeff j = gr.proj q (r.val.coeff j) := fun q r j =>
    laurent_proj_sum_coeff (gr.proj q) r.val j
  let projGr (q : ℕ) : H.grW →ₗ[K] H.grW :=
    Submodule.liftQ (H.toIncreasing.shift.restrictScalars K)
      (H.toIncreasing.proj.toLinearMap.comp (p_rees q))
      (fun r hr => by
        change H.toIncreasing.proj (p_rees q r) = 0
        rw [Increasing.proj, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        intro j
        rw [hp_coeff]
        exact H.toIncreasing_proj_mem q (j - 1) (hr j))
  have hproj_term : ∀ (q : ℕ) (m : ℤ) (x : H.toIncreasing.space m),
      projGr q (H.toIncreasing.term m x) =
        H.toIncreasing.term m ⟨gr.proj q x.val, H.toIncreasing_proj_mem q m x.property⟩ := by
    intro q m x
    change H.toIncreasing.proj (p_rees q (H.toIncreasing.toIndexedAlgebra.incl m x)) = _
    refine congrArg H.toIncreasing.proj (Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun j => ?_)
    rw [hp_coeff]
    change gr.proj q ((AddMonoidAlgebra.single m x.val).coeff j) =
      (AddMonoidAlgebra.single m (gr.proj q x.val)).coeff j
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs <;> simp
  have hproj_idem : ∀ (q i : ℕ) (y : H.grW),
      projGr q (projGr i y) = if q = i then projGr i y else 0 := by
    intro q i y
    induction y using H.toIncreasing.induction with
    | zero => simp
    | add u v hu hv =>
      rw [map_add, map_add, hu, hv]
      split_ifs <;> simp
    | hom m x =>
      rw [hproj_term, hproj_term]
      by_cases hqi : q = i
      · subst hqi
        rw [ite_eq_left rfl]
        congr 1; apply Subtype.ext
        change gr.proj q (gr.proj q x.val) = gr.proj q x.val
        rw [gr.proj_idem, ite_eq_left rfl]
      · rw [ite_eq_right hqi]
        have hzero : (⟨gr.proj q (gr.proj i x.val),
            H.toIncreasing_proj_mem q m (H.toIncreasing_proj_mem i m x.property)⟩ :
            H.toIncreasing.space m) = 0 := by
          apply Subtype.ext
          change gr.proj q (gr.proj i x.val) = 0
          rw [gr.proj_idem, ite_eq_right hqi]
        rw [hzero, map_zero]
  exact
    { proj := projGr
      proj_idem := hproj_idem
      decompose := fun y => by
        classical
        induction y using H.toIncreasing.induction with
        | zero => exact ⟨∅, by simp⟩
        | add u v hu hv =>
          obtain ⟨Su, hSu⟩ := hu
          obtain ⟨Sv, hSv⟩ := hv
          refine ⟨Su ∪ Sv, ?_⟩
          have hsub : ∀ (w : H.grW) (S T : Finset ℕ), S ⊆ T →
              (∑ q ∈ S, projGr q w = w) → ∑ q ∈ T, projGr q w = w := by
            intro w S T hST hSw
            rw [← Finset.sum_subset hST]
            · exact hSw
            · intro k _ hkS
              conv_lhs => rw [← hSw]
              rw [map_sum]
              refine Finset.sum_eq_zero fun q hq => ?_
              rw [hproj_idem k q w, ite_eq_right (fun h : k = q => hkS (h ▸ hq))]
          simp_rw [map_add, Finset.sum_add_distrib]
          rw [hsub u Su (Su ∪ Sv) Finset.subset_union_left hSu,
            hsub v Sv (Su ∪ Sv) Finset.subset_union_right hSv]
        | hom m x =>
          obtain ⟨S, hS⟩ := gr.decompose x.val
          refine ⟨S, ?_⟩
          simp_rw [hproj_term]
          rw [← map_sum]
          congr 1; apply Subtype.ext; simpa [Submodule.coe_sum] using hS
      proj_one := fun q => by
        rw [← H.toIncreasing.term_one, hproj_term]
        by_cases hq : q = 0
        · subst hq
          rw [ite_eq_left rfl]
          congr 1; apply Subtype.ext
          change gr.proj 0 1 = 1
          rw [gr.proj_one, ite_eq_left rfl]
        · rw [ite_eq_right hq]
          have hzero : (⟨gr.proj q 1, H.toIncreasing_proj_mem q 0 H.toIncreasing.one⟩ :
              H.toIncreasing.space 0) = 0 := by
            apply Subtype.ext
            change gr.proj q 1 = 0
            rw [gr.proj_one, ite_eq_right hq]
          rw [hzero, map_zero]
      proj_mul := fun r p q y₁ y₂ => by
        induction y₁ using H.toIncreasing.induction with
        | zero => simp
        | add u v hu hv =>
          simp only [map_add, add_mul, hu, hv]
          split_ifs <;> simp
        | hom m x =>
          induction y₂ using H.toIncreasing.induction with
          | zero => simp
          | add u v hu hv =>
            simp only [map_add, mul_add, hu, hv]
            split_ifs <;> simp
          | hom n z =>
            rw [hproj_term, hproj_term, H.toIncreasing.term_mul, hproj_term]
            by_cases hr : r = p + q
            · subst hr
              rw [ite_eq_left rfl]
              congr 1; apply Subtype.ext
              change gr.proj (p + q) (gr.proj p x.val * gr.proj q z.val) =
                gr.proj p x.val * gr.proj q z.val
              rw [gr.proj_mul, ite_eq_left rfl]
            · rw [ite_eq_right hr]
              have hzero : (⟨gr.proj r (gr.proj p x.val * gr.proj q z.val),
                  H.toIncreasing_proj_mem r (m + n)
                    (H.toIncreasing.mul (H.toIncreasing_proj_mem p m x.property)
                      (H.toIncreasing_proj_mem q n z.property))⟩ :
                  H.toIncreasing.space (m + n)) = 0 := by
                apply Subtype.ext
                change gr.proj r (gr.proj p x.val * gr.proj q z.val) = 0
                rw [gr.proj_mul, ite_eq_right hr]
              rw [hzero, map_zero] }

/-- **Proposition `prop:double` (`z = 0` shifted presentation):**
Setting `z = 0` in `doubleRees H φ` gives the shifted Rees algebra
`⨁_{q ≥ 0} (gr_W A₀)_q · t^{-q} · K[t]` (`Family.Rees K (grWNatGrading H).selfFilt`). -/
def doubleReesModZEquivShifted (φ : A₀ ≃ₐ[K] A) :
    letI := H.doubleReesPolyTAlgebra φ
    (H.doubleRees φ ⧸ Ideal.span ({H.zDouble φ} : Set (H.doubleRees φ))) ≃ₐ[Polynomial K]
      Family.Rees K H.grWNatGrading.selfFilt := by
  letI := H.doubleReesPolyTAlgebra φ
  letI := polyMapAlgebra K H.grW
  exact (H.doubleReesModZEquivPolyGrW φ).trans H.grWNatGrading.selfConstantReesEquiv

end HeightFiltration

/-! ### Persistence of `IsDomain`, `Algebra.FiniteType K`, `IsIntegrallyClosed`, and `FRegular.Strong` under `R ↦ Polynomial R` -/

section PolynomialPersistence

theorem polynomial_isDomain {R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (Polynomial R) :=
  inferInstance

theorem polynomial_finiteType {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] :
    Algebra.FiniteType K (Polynomial R) := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType K R›.out
  let gen : Finset (Polynomial R) := insert Polynomial.X (s.image Polynomial.C)
  have hX : Polynomial.X ∈ Algebra.adjoin K (gen : Set (Polynomial R)) :=
    Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self Polynomial.X _))
  have hC : ∀ r : R, Polynomial.C r ∈ Algebra.adjoin K (gen : Set (Polynomial R)) := by
    intro r
    have hr : r ∈ Algebra.adjoin K (s : Set R) := by rw [hs]; exact Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Polynomial.C hx)))
    | algebraMap c =>
      rw [← Polynomial.algebraMap_eq]
      exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  refine ⟨⟨gen, eq_top_iff.mpr fun p _ => ?_⟩⟩
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => exact Subalgebra.add_mem _ (h₁ trivial) (h₂ trivial)
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact Subalgebra.mul_mem _ (hC r) (Subalgebra.pow_mem _ hX n)

private theorem isIntegral_coeff_multiset_prod {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (s : Multiset S) (hs : ∀ α ∈ s, IsIntegral R α) :
    ∀ k : ℕ, IsIntegral R ((s.map fun α => Polynomial.X - Polynomial.C α).prod.coeff k) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | cons α s ih =>
    intro k
    have hα : IsIntegral R α := hs α (Multiset.mem_cons_self α s)
    have hs' : ∀ β ∈ s, IsIntegral R β := fun β hβ => hs β (Multiset.mem_cons_of_mem hβ)
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    refine IsIntegral.sub ?_ (hα.mul (ih hs' k))
    cases k with
    | zero => rw [Polynomial.coeff_X_mul_zero]; exact isIntegral_zero
    | succ k => rw [Polynomial.coeff_X_mul]; exact ih hs' k

/-- Normality (`IsIntegrallyClosed`) persists under polynomial extension `R ↦ Polynomial R`
for every integrally closed domain `R`. -/
theorem polynomial_isIntegrallyClosed {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] :
    IsIntegrallyClosed (Polynomial R) := by
  rw [isIntegrallyClosed_iff (FractionRing (Polynomial R))]
  intro x hx
  let K := FractionRing R
  let ιK : R →+* K := algebraMap R K
  have hιK : Function.Injective ιK := IsFractionRing.injective R K
  let mapRK : Polynomial R →+* Polynomial K := Polynomial.mapRingHom ιK
  have hmapRK : Function.Injective mapRK := Polynomial.map_injective ιK hιK
  have hmap_le : nonZeroDivisors (Polynomial R) ≤ Submonoid.comap mapRK (nonZeroDivisors (Polynomial K)) :=
    fun y hy => Submonoid.mem_comap.mpr <| mem_nonZeroDivisors_of_ne_zero (fun h0 =>
      nonZeroDivisors.ne_zero hy (hmapRK (h0.trans (map_zero mapRK).symm)))
  let inclF : FractionRing (Polynomial R) →+* FractionRing (Polynomial K) :=
    IsLocalization.map (FractionRing (Polynomial K)) mapRK hmap_le
  have hinclF : Function.Injective inclF := inclF.injective
  have hcomm : inclF.comp (algebraMap (Polynomial R) (FractionRing (Polynomial R))) =
      (algebraMap (Polynomial K) (FractionRing (Polynomial K))).comp mapRK :=
    RingHom.ext fun p =>
      IsLocalization.map_eq (S := FractionRing (Polynomial R)) (Q := FractionRing (Polynomial K))
        (M := nonZeroDivisors (Polynomial R)) (T := nonZeroDivisors (Polynomial K)) hmap_le p
  -- `inclF x` is integral over `Polynomial K`, hence lies in `Polynomial K`
  obtain ⟨P, hPmonic, hPx⟩ := hx
  have hxK_int : IsIntegral (Polynomial K) (inclF x) := by
    refine ⟨P.map mapRK, hPmonic.map mapRK, ?_⟩
    rw [Polynomial.eval₂_map]
    have h0 := congrArg inclF hPx
    rw [map_zero, Polynomial.hom_eval₂] at h0
    rwa [hcomm] at h0
  obtain ⟨f, hf⟩ := (isIntegrallyClosed_iff (FractionRing (Polynomial K))).mp
    (inferInstance : IsIntegrallyClosed (Polynomial K)) hxK_int
  have hPf : P.eval₂ mapRK f = 0 := by
    apply IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
    rw [map_zero, Polynomial.hom_eval₂, ← hcomm, hf]
    have h0 := congrArg inclF hPx
    rw [map_zero, Polynomial.hom_eval₂] at h0
    exact h0
  -- Choose `m` larger than `f.natDegree` and all `(P.coeff i).natDegree`
  let m : ℕ := 1 + max f.natDegree (P.support.sup fun i => (P.coeff i).natDegree)
  have hm_f : f.natDegree < m := by omega
  have hm_P : ∀ i ∈ P.support, (P.coeff i).natDegree < m := fun i hi => by
    have hle : (P.coeff i).natDegree ≤ P.support.sup fun j => (P.coeff j).natDegree :=
      Finset.le_sup (f := fun j => (P.coeff j).natDegree) hi
    omega
  let g : Polynomial K := Polynomial.X ^ m - f
  have hg_monic : g.Monic := by
    have hdeg : f.degree < (Polynomial.X ^ m : Polynomial K).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hm_f)
    exact (Polynomial.monic_X_pow m).sub_of_left hdeg
  let Q : Polynomial R := P.eval (Polynomial.X ^ m)
  have hQ_monic : Q.Monic := by
    let n := P.natDegree
    have hQeq : Q = (Polynomial.X ^ m) ^ n +
        ∑ i ∈ Finset.range n, P.coeff i * (Polynomial.X ^ m) ^ i := by
      change P.eval (Polynomial.X ^ m) = _
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hPmonic.coeff_natDegree, one_mul,
        add_comm]
    rw [hQeq, ← pow_mul]
    apply (Polynomial.monic_X_pow (m * n)).add_of_left
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (m * n))).mpr fun i hi => ?_
    have hin : i < n := Finset.mem_range.mp hi
    by_cases hci : P.coeff i = 0
    · rw [hci, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hmem : i ∈ P.support := Polynomial.mem_support_iff.mpr hci
      have hdeg1 : (P.coeff i).natDegree < m := hm_P i hmem
      have hle : (P.coeff i * (Polynomial.X ^ m) ^ i).natDegree ≤
          (P.coeff i).natDegree + m * i := by
        rw [← pow_mul]
        exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X_pow])
      have hlt : (P.coeff i * (Polynomial.X ^ m) ^ i).natDegree < m * n := by
        calc
          (P.coeff i * (Polynomial.X ^ m) ^ i).natDegree ≤ (P.coeff i).natDegree + m * i := hle
          _ < m + m * i := Nat.add_lt_add_right hdeg1 (m * i)
          _ = m * (i + 1) := by ring
          _ ≤ m * n := Nat.mul_le_mul_left m hin
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
  have hgdvd : g ∣ Q.map ιK := by
    let PK : Polynomial (Polynomial K) := P.map mapRK
    have h1 := Polynomial.sub_dvd_eval_sub (Polynomial.X ^ m) f PK
    have hev_f : PK.eval f = 0 := by
      rw [Polynomial.eval_map]; exact hPf
    have hev_Xm : PK.eval (Polynomial.X ^ m) = Q.map ιK := by
      rw [Polynomial.eval_map]
      change P.eval₂ mapRK (Polynomial.X ^ m) = mapRK (P.eval (Polynomial.X ^ m))
      symm
      rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
      congr 1
      change mapRK (Polynomial.X ^ m) = Polynomial.X ^ m
      rw [map_pow]; exact congrArg (· ^ m) (Polynomial.map_X ιK)
    rwa [hev_f, sub_zero, hev_Xm] at h1
  obtain ⟨h, hQgh⟩ := hgdvd
  -- Pass to `AlgebraicClosure K` to show all coefficients of `g` are integral over `R`
  let Kbar := AlgebraicClosure K
  let jK : K →+* Kbar := algebraMap K Kbar
  let gbar : Polynomial Kbar := g.map jK
  have hgbar_monic : gbar.Monic := hg_monic.map jK
  have hgbar_splits : gbar.Splits := IsAlgClosed.splits gbar
  have hgbar_prod : gbar = (gbar.roots.map fun α => Polynomial.X - Polynomial.C α).prod := by
    have h := hgbar_splits.eq_prod_roots
    rwa [hgbar_monic.leadingCoeff, map_one, one_mul] at h
  have hroots_int : ∀ α ∈ gbar.roots, IsIntegral R α := by
    intro α hα
    have hα0 : gbar.IsRoot α := (Polynomial.mem_roots hgbar_monic.ne_zero).mp hα
    refine ⟨Q, hQ_monic, ?_⟩
    change Polynomial.aeval α Q = 0
    rw [Polynomial.aeval_def]
    have hQbar : Q.map (algebraMap R Kbar) = gbar * h.map jK := by
      have hcomp : algebraMap R Kbar = jK.comp ιK :=
        IsScalarTower.algebraMap_eq R K Kbar
      rw [hcomp, ← Polynomial.map_map, hQgh, Polynomial.map_mul]
    rw [← Polynomial.eval_map, hQbar, Polynomial.eval_mul, hα0, zero_mul]
  have hg_in_R : ∀ k : ℕ, ∃ r : R, ιK r = g.coeff k := by
    intro k
    have hint_bar : IsIntegral R (jK (g.coeff k)) := by
      rw [← Polynomial.coeff_map]
      change IsIntegral R (gbar.coeff k)
      rw [hgbar_prod]
      exact isIntegral_coeff_multiset_prod gbar.roots hroots_int k
    have hint_K : IsIntegral R (g.coeff k) := by
      obtain ⟨p, hpm, hp0⟩ := hint_bar
      refine ⟨p, hpm, ?_⟩
      apply jK.injective
      rw [map_zero, Polynomial.hom_eval₂]
      exact hp0
    exact (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed R› hint_K
  choose gR hgR using hg_in_R
  let gPoly : Polynomial R := ∑ k ∈ g.support, Polynomial.monomial k (gR k)
  have hgPoly_map : gPoly.map ιK = g := by
    ext k
    rw [Polynomial.coeff_map, NatGrading.coeff_finset_sum]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hk : k ∈ g.support
    · rw [Finset.sum_eq_single k]
      · simp [hgR k]
      · intro j _ hjk; rw [ite_eq_right hjk]
      · intro hnot; exact (hnot hk).elim
    · rw [Polynomial.notMem_support_iff.mp hk]
      have h0 : ∑ j ∈ g.support, (if j = k then gR j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => ite_eq_right (fun h : j = k => hk (h ▸ hj))
      rw [h0, map_zero]
  refine ⟨Polynomial.X ^ m - gPoly, ?_⟩
  apply hinclF
  have h1 : inclF (algebraMap (Polynomial R) (FractionRing (Polynomial R))
      (Polynomial.X ^ m - gPoly)) =
      algebraMap (Polynomial K) (FractionRing (Polynomial K))
        (mapRK (Polynomial.X ^ m - gPoly)) :=
    RingHom.congr_fun hcomm _
  rw [h1, ← hf]
  congr 1
  change (Polynomial.X ^ m - gPoly).map ιK = f
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, hgPoly_map]
  simp [g]

/-- Strong `F`-regularity (`Vertex.FRegular.Strong`) persists under polynomial extension
`R ↦ Polynomial R` for every characteristic-two domain `R`. -/
theorem strong_polynomial {R : Type} [CommRing R] [IsDomain R] [CharP R 2]
    (h : Vertex.FRegular.Strong R) :
    Vertex.FRegular.Strong (Polynomial R) := by
  intro p hp
  obtain ⟨d, u, hd, hu, hu1⟩ := h.positive_one
  obtain ⟨e₀, f₀, hf₀, hf₀c⟩ := h p.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hp)
  -- Iterate `u` `n := p.natDegree` times so the Frobenius exponent exceeds `p.natDegree`
  let n := p.natDegree
  have hiter : ∀ k : ℕ, ∃ g : R →+ R, Vertex.FRegular.FLinear (k * d) g ∧ g 1 = 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨AddMonoidHom.id R, fun x y => by simp, rfl⟩
    | succ k ih =>
      obtain ⟨g, hg, hg1⟩ := ih
      refine ⟨u.comp g, ?_, by rw [AddMonoidHom.comp_apply, hg1, hu1]⟩
      have hcomp := hu.comp hg
      rwa [show d + k * d = (k + 1) * d by ring] at hcomp
  obtain ⟨g, hg, hg1⟩ := hiter n
  let φ : R →+ R := g.comp f₀
  have hφ : Vertex.FRegular.FLinear (n * d + e₀) φ := hg.comp hf₀
  have hφc : φ p.leadingCoeff = 1 := by
    rw [AddMonoidHom.comp_apply, hf₀c, hg1]
  have hlt : p.natDegree < 2 ^ (n * d + e₀) := by
    have hle : n ≤ n * d + e₀ :=
      le_trans (Nat.le_mul_of_pos_right n hd) (Nat.le_add_right _ _)
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
  exact ⟨n * d + e₀, Vertex.FRegular.Thin.op (n * d + e₀) p.natDegree φ,
    Vertex.FRegular.Thin.linear hφ hlt,
    (Vertex.FRegular.Thin.isolates p hlt).trans ((congrArg Polynomial.C hφc).trans (map_one _))⟩

end PolynomialPersistence

/-! ### Instantiation of `prop:double` on the ambient reductive group `G` given `IsSplitting G red φ` -/

section AmbientGroupDouble

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {red : G.Reductive}
  {φ : G.FirstExt ≃ₐ[K] G.T}

theorem firstExt_inducedFilt_eq_F (hφ : IsSplitting G red φ) (q : ℕ) :
    (firstExtNatGrading G).inducedFilt φ q = G.F q := by
  ext a
  change φ.symm a ∈ (firstExtNatGrading G).tail q ↔ a ∈ G.F q
  have hiff := hφ.mem_F_iff q (φ.symm a)
  rw [AlgEquiv.apply_symm_apply] at hiff
  exact hiff.symm

/-- Canonical identification of `Family.Rees K ((firstExtNatGrading G).inducedFilt φ)` with
`G.tateRees` under `hφ : IsSplitting G red φ`. -/
def inducedReesEquivTateRees (hφ : IsSplitting G red φ) :
    Family.Rees K ((firstExtNatGrading G).inducedFilt φ) ≃ₐ[Polynomial K] G.tateRees := by
  have heq : (firstExtNatGrading G).inducedFilt φ = G.F :=
    funext (firstExt_inducedFilt_eq_F hφ)
  let h1 : (Family.filtration K ((firstExtNatGrading G).inducedFilt φ)).Preserves
      (Family.filtration K G.F) (AlgHom.id K G.T) :=
    fun m x hx => by change x ∈ G.F (-m).toNat; rw [← heq]; exact hx
  let h2 : (Family.filtration K G.F).Preserves
      (Family.filtration K ((firstExtNatGrading G).inducedFilt φ)) (AlgHom.id K G.T) :=
    fun m x hx => by
      change x ∈ (firstExtNatGrading G).inducedFilt φ (-m).toNat; rw [heq]; exact hx
  exact AlgEquiv.ofAlgHom h1.paramMap h2.paramMap
    (AlgHom.ext fun y => Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun i => by
      rw [AlgHom.comp_apply, AlgHom.id_apply, h1.param_coeff, h2.param_coeff]; rfl)
    (AlgHom.ext fun y => Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun i => by
      rw [AlgHom.comp_apply, AlgHom.id_apply, h2.param_coeff, h1.param_coeff]; rfl)

/-- Direct connection to `ConstantRees.IsSplitting.constantReesEquiv`: the general
`constantReesEquiv` of `firstExtNatGrading G` composed with `inducedReesEquivTateRees`
equals `hφ.constantReesEquiv`. -/
theorem constantReesEquiv_eq_tateRees (hφ : IsSplitting G red φ) (p : Polynomial G.FirstExt) :
    inducedReesEquivTateRees hφ ((firstExtNatGrading G).constantReesEquiv φ p) =
      hφ.constantReesEquiv p := by
  let _ := ConstantRees.polyExtAlgebra G
  let _ := polyMapAlgebra K G.FirstExt
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | monomial n x =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
    congr 1
    · apply Subtype.ext; apply AddMonoidAlgebra.ext; ext i
      rw [NatGrading.constantReesEquiv_C]
      have hC' : hφ.constantReesEquiv (Polynomial.C x) = hφ.toTateReesBase x :=
        hφ.constantReesHom_C x
      rw [hC']
      change ((firstExtNatGrading G).toReesBase φ x).val.coeff i = (hφ.toTateReesBase x).val.coeff i
      rw [(firstExtNatGrading G).toReesBase_coeff, hφ.toTateReesBase_coeff]
      split_ifs with hi
      · congr 1
        have hnat : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg hi
        change G.extInternal.proj ((-i).toNat : ℤ) x = G.extInternal.proj (-i) x
        rw [hnat]
      · rfl
    · congr 1
      apply Subtype.ext; apply AddMonoidAlgebra.ext; ext i
      rw [NatGrading.constantReesEquiv_X]
      have hX' : hφ.constantReesEquiv Polynomial.X = Family.t K G.F := hφ.constantReesHom_X
      rw [hX']
      rfl

/-- The ambient double Rees algebra `⨁_{m ≥ 0} W_m (G.tateRees) · z^m ⊆ Polynomial G.tateRees`. -/
def tateDoubleRees (hφ : IsSplitting G red φ) (H : HeightFiltration (firstExtNatGrading G)) :
    Subalgebra K (Polynomial G.tateRees) :=
  let e : Polynomial (Family.Rees K ((firstExtNatGrading G).inducedFilt φ)) →ₐ[K]
      Polynomial G.tateRees :=
    { toRingHom := Polynomial.mapRingHom (inducedReesEquivTateRees hφ).toRingHom
      commutes' := fun c => by
        change (Polynomial.C (algebraMap K _ c)).map (inducedReesEquivTateRees hφ).toRingHom =
          Polynomial.C (algebraMap K G.tateRees c)
        rw [Polynomial.map_C]
        exact congrArg Polynomial.C (((inducedReesEquivTateRees hφ).restrictScalars K).commutes c) }
  (H.doubleRees φ).map e

/-- The `K[z][t]`-algebra structure on `tateDoubleRees hφ H`. -/
@[instance_reducible]
def tateDoubleReesPolyPolyAlgebra (hφ : IsSplitting G red φ)
    (H : HeightFiltration (firstExtNatGrading G)) :
    Algebra (Polynomial (Polynomial K)) (tateDoubleRees hφ H) :=
  letI := H.doubleReesPolyPolyAlgebra φ
  let e : Polynomial (Family.Rees K ((firstExtNatGrading G).inducedFilt φ)) ≃ₐ[K]
      Polynomial G.tateRees :=
    { toRingEquiv := HeightFiltration.polyMapRingEquiv (inducedReesEquivTateRees hφ).toRingEquiv
      commutes' := fun c => by
        change (Polynomial.C (algebraMap K _ c)).map (inducedReesEquivTateRees hφ).toRingHom =
          Polynomial.C (algebraMap K G.tateRees c)
        rw [Polynomial.map_C]
        exact congrArg Polynomial.C (((inducedReesEquivTateRees hφ).restrictScalars K).commutes c) }
  let eqv : H.doubleRees φ ≃ₐ[K] tateDoubleRees hφ H :=
    Subalgebra.equivMapOfInjective (H.doubleRees φ) e.toAlgHom e.injective
  (eqv.toRingHom.comp (algebraMap (Polynomial (Polynomial K)) (H.doubleRees φ))).toAlgebra

/-- Ambient group instantiation of `prop:double` directly on `G.tateRees`:
explicit `K[z][t]`-algebra isomorphism `Polynomial H.heightRees ≃ₐ[K[z][t]] tateDoubleRees hφ H`. -/
def groupDoubleReesEquiv (hφ : IsSplitting G red φ)
    (H : HeightFiltration (firstExtNatGrading G)) :
    letI := H.heightReesPolyAlgebra
    letI := polyMapAlgebra (Polynomial K) H.heightRees
    letI := tateDoubleReesPolyPolyAlgebra hφ H
    Polynomial H.heightRees ≃ₐ[Polynomial (Polynomial K)] tateDoubleRees hφ H := by
  letI := H.heightReesPolyAlgebra
  letI := polyMapAlgebra (Polynomial K) H.heightRees
  letI := H.doubleReesPolyPolyAlgebra φ
  letI := tateDoubleReesPolyPolyAlgebra hφ H
  let e : Polynomial (Family.Rees K ((firstExtNatGrading G).inducedFilt φ)) ≃ₐ[K]
      Polynomial G.tateRees :=
    { toRingEquiv := HeightFiltration.polyMapRingEquiv (inducedReesEquivTateRees hφ).toRingEquiv
      commutes' := fun c => by
        change (Polynomial.C (algebraMap K _ c)).map (inducedReesEquivTateRees hφ).toRingHom =
          Polynomial.C (algebraMap K G.tateRees c)
        rw [Polynomial.map_C]
        exact congrArg Polynomial.C (((inducedReesEquivTateRees hφ).restrictScalars K).commutes c) }
  let eqvK : H.doubleRees φ ≃ₐ[K] tateDoubleRees hφ H :=
    Subalgebra.equivMapOfInjective (H.doubleRees φ) e.toAlgHom e.injective
  let eqv : H.doubleRees φ ≃ₐ[Polynomial (Polynomial K)] tateDoubleRees hφ H :=
    { toRingEquiv := eqvK.toRingEquiv
      commutes' := fun _ => rfl }
  exact (H.doubleReesEquiv φ).trans eqv

theorem groupDoubleRees_free (hφ : IsSplitting G red φ)
    (H : HeightFiltration (firstExtNatGrading G)) :
    letI := tateDoubleReesPolyPolyAlgebra hφ H
    Module.Free (Polynomial (Polynomial K)) (tateDoubleRees hφ H) := by
  let _ := H.heightReesPolyAlgebra
  let _ := polyMapAlgebra (Polynomial K) H.heightRees
  let _ := tateDoubleReesPolyPolyAlgebra hφ H
  have hfree : Module.Free (Polynomial (Polynomial K)) (Polynomial H.heightRees) :=
    HeightFiltration.polynomial_free_of_free H.heightRees_free
  exact Module.Free.of_equiv (groupDoubleReesEquiv hφ H).toLinearEquiv

/-- Ambient group instantiation of `eq:bifiltration` and `eq:row` for `G.T`. -/
def groupBifiltrationEquiv (H : HeightFiltration (firstExtNatGrading G)) (m : ℕ) :
    H.grFHeight φ m ≃ₗ[K] H.W m :=
  H.bifiltrationEquiv φ m

def groupRowEquiv (H : HeightFiltration (firstExtNatGrading G)) (q m : ℕ) :
    let S : Submodule K G.T :=
      ((firstExtNatGrading G).inducedFilt φ q).restrictScalars K ⊓ H.onTarget φ m
    let T : Submodule K S :=
      (((firstExtNatGrading G).inducedFilt φ q).restrictScalars K ⊓ H.onTargetPrev φ m).comap
        S.subtype
    (S ⧸ T) ≃ₗ[K] H.rowDegGe q m :=
  H.rowEquiv φ q m

end AmbientGroupDouble

end PropDouble

/-! ## Part 4: Corollary `cor:normalcone` (extended Rees rings, DVR at `(t)`,
generic reducedness of the tangent cone, and normality at the generic point of `t = 0`) -/

section CorNormalCone

/-! ### General DVR criterion and Nakayama-over-DVR free basis -/

/-- Every nonzero element of a local domain with principal maximal ideal `(π)` and separated
`π`-adic filtration factors as `u * π ^ k` with `u` a unit. -/
theorem uniformizer_factorization {V : Type*} [CommRing V] [IsDomain V] [IsLocalRing V]
    (π : V) (hm : IsLocalRing.maximalIdeal V = Ideal.span ({π} : Set V))
    (hsep : ∀ v : V, (∀ k : ℕ, π ^ k ∣ v) → v = 0)
    {v : V} (hv : v ≠ 0) :
    ∃ (k : ℕ) (u : Vˣ), v = (u : V) * π ^ k := by
  classical
  have hex : ∃ m : ℕ, ¬ (π ^ m ∣ v) := by
    by_contra h
    push Not at h
    exact hv (hsep v h)
  let m := Nat.find hex
  have hm_ndvd : ¬ (π ^ m ∣ v) := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm_ndvd
    exact hm_ndvd (one_dvd v)
  let k := m - 1
  have hk_lt : k < m := by omega
  have hk_succ : k + 1 = m := by omega
  have hkdvd : π ^ k ∣ v := by
    by_contra hnd
    exact Nat.find_min hex hk_lt hnd
  rcases hkdvd with ⟨w, hvw⟩
  have hw_not_mem : w ∉ IsLocalRing.maximalIdeal V := by
    intro hw
    rw [hm, Ideal.mem_span_singleton] at hw
    rcases hw with ⟨q, rfl⟩
    apply hm_ndvd
    refine ⟨q, ?_⟩
    rw [hvw, ← hk_succ, pow_succ]
    ring
  obtain ⟨u, hu⟩ := (IsLocalRing.notMem_maximalIdeal.mp hw_not_mem)
  refine ⟨k, u, ?_⟩
  rw [hvw, ← hu, mul_comm]

/-- Any local domain with principal nonzero maximal ideal `(π)` and separated `π`-adic filtration
is a discrete valuation ring (`IsDiscreteValuationRing`). -/
theorem isDiscreteValuationRing_of_uniformizer {V : Type*} [CommRing V] [IsDomain V] [IsLocalRing V]
    (π : V) (hπ0 : π ≠ 0)
    (hm : IsLocalRing.maximalIdeal V = Ideal.span ({π} : Set V))
    (hsep : ∀ v : V, (∀ k : ℕ, π ^ k ∣ v) → v = 0) :
    IsDiscreteValuationRing V := by
  classical
  have hpir : IsPrincipalIdealRing V := ⟨fun I => by
    by_cases hI : I = ⊥
    · rw [hI]; exact ⟨⟨0, by simp⟩⟩
    · have hex_nz : ∃ x ∈ I, x ≠ 0 := by
        by_contra h
        push Not at h
        exact hI (eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (h x hx))
      obtain ⟨x, hxI, hx0⟩ := hex_nz
      obtain ⟨k, u, rfl⟩ := uniformizer_factorization π hm hsep hx0
      have hpow : ∃ n : ℕ, π ^ n ∈ I := by
        refine ⟨k, ?_⟩
        have h1 := Ideal.mul_mem_left I (u⁻¹ : Vˣ).val hxI
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using h1
      let k₀ := Nat.find hpow
      have hk₀ : π ^ k₀ ∈ I := Nat.find_spec hpow
      refine ⟨⟨π ^ k₀, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hk₀))⟩⟩
      intro y hy
      by_cases hy0 : y = 0
      · rw [hy0]; exact Ideal.zero_mem _
      · obtain ⟨j, v, rfl⟩ := uniformizer_factorization π hm hsep hy0
        have hjI : π ^ j ∈ I := by
          have h1 := Ideal.mul_mem_left I (v⁻¹ : Vˣ).val hy
          simpa only [← mul_assoc, Units.inv_mul, one_mul] using h1
        have hle : k₀ ≤ j := Nat.find_min' hpow hjI
        rw [Ideal.mem_span_singleton]
        refine ⟨(v : V) * π ^ (j - k₀), ?_⟩
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hle]⟩
  have hmax_ne : IsLocalRing.maximalIdeal V ≠ ⊥ := by
    intro hbot
    have hmem : π ∈ IsLocalRing.maximalIdeal V := by
      rw [hm]; exact Ideal.subset_span rfl
    rw [hbot, Ideal.mem_bot] at hmem
    exact hπ0 hmem
  exact IsDiscreteValuationRing.mk hmax_ne

/-- **Nakayama-over-DVR free basis:** Over a local domain `V` with principal maximal ideal `(π)`
and separated `π`-adic filtration, every finite torsion-free `V`-module `M` has a `V`-basis of
cardinality `d = Module.finrank (V ⧸ maximalIdeal V) (M ⧸ maximalIdeal V • ⊤)`. -/
noncomputable def dvr_finite_torsionFree_basis {V M : Type} [CommRing V] [IsDomain V] [IsLocalRing V]
    [AddCommGroup M] [Module V M] [Module.Finite V M]
    (htf : ∀ (v : V) (x : M), v • x = 0 → v = 0 ∨ x = 0)
    (π : V) (hm : IsLocalRing.maximalIdeal V = Ideal.span ({π} : Set V))
    (hsep : ∀ v : V, (∀ k : ℕ, π ^ k ∣ v) → v = 0) :
    let mV := IsLocalRing.maximalIdeal V
    letI : Field (V ⧸ mV) := Ideal.Quotient.field mV
    let Mbar := M ⧸ (mV • (⊤ : Submodule V M))
    Module.Basis (Fin (Module.finrank (V ⧸ mV) Mbar)) V M := by
  classical
  let mV := IsLocalRing.maximalIdeal V
  letI : Field (V ⧸ mV) := Ideal.Quotient.field mV
  let Mbar := M ⧸ (mV • (⊤ : Submodule V M))
  let mkQ : M →ₗ[V] Mbar := Submodule.mkQ (mV • (⊤ : Submodule V M))
  let mkS : M →ₛₗ[Ideal.Quotient.mk mV] Mbar :=
    { toFun := mkQ
      map_add' := mkQ.map_add
      map_smul' := fun v x => rfl }
  have hMbar_fin : Module.Finite (V ⧸ mV) Mbar :=
    Module.Finite.of_surjective mkS (Submodule.mkQ_surjective _)
  let d := Module.finrank (V ⧸ mV) Mbar
  let b : Module.Basis (Fin d) (V ⧸ mV) Mbar := Module.finBasis (V ⧸ mV) Mbar
  have hlift : ∀ i : Fin d, ∃ x : M, mkQ x = b i := fun i => Submodule.mkQ_surjective _ (b i)
  let x : Fin d → M := fun i => (hlift i).choose
  have hx_mk : ∀ i : Fin d, mkQ (x i) = b i := fun i => (hlift i).choose_spec
  -- Spanning via Nakayama's lemma (`Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul`)
  have hspan : ⊤ ≤ Submodule.span V (Set.range x) := by
    let N : Submodule V M := Submodule.span V (Set.range x)
    have hsup : N ⊔ (mV • (⊤ : Submodule V M)) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : mkQ y = ∑ i : Fin d, b.repr (mkQ y) i • b i :=
        (b.sum_repr (mkQ y)).symm
      choose c hc using fun i : Fin d => Ideal.Quotient.mk_surjective (b.repr (mkQ y) i)
      let y' : M := ∑ i : Fin d, c i • x i
      have hy'N : y' ∈ N :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hdiff : y - y' ∈ mV • (⊤ : Submodule V M) := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change mkQ (y - y') = 0
        rw [map_sub, sub_eq_zero, hy, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hc i, ← hx_mk i]
        exact (map_smulₛₗ mkS (c i) (x i)).symm
      rw [show y = y' + (y - y') by abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hy'N) (Submodule.mem_sup_right hdiff)
    have hQfg : (⊤ : Submodule V (M ⧸ N)).FG :=
      Module.Finite.fg_top (R := V) (M := M ⧸ N)
    have hQle : (⊤ : Submodule V (M ⧸ N)) ≤ mV • (⊤ : Submodule V (M ⧸ N)) := by
      intro q _
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N q
      have hy : y ∈ N ⊔ (mV • (⊤ : Submodule V M)) := by rw [hsup]; trivial
      rw [Submodule.mem_sup] at hy
      rcases hy with ⟨n, hn, z, hz, rfl⟩
      have hmk : (Submodule.Quotient.mk (n + z) : M ⧸ N) = Submodule.Quotient.mk z := by
        rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero N).mpr hn, zero_add]
      rw [hmk]
      have hmap : ∀ w ∈ mV • (⊤ : Submodule V M),
          Submodule.mkQ N w ∈ mV • (⊤ : Submodule V (M ⧸ N)) := fun w hw =>
        Submodule.smul_induction_on hw
          (fun v hv u _ => by rw [map_smul]; exact Submodule.smul_mem_smul hv trivial)
          (fun _ _ ih₁ ih₂ => by rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂)
      exact hmap z hz
    obtain ⟨e, he, hfix⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul mV
      (⊤ : Submodule V (M ⧸ N)) hQfg hQle
    have hunit : IsUnit (1 - e) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h1 : (1 : V) ∈ mV := by
        have := Submodule.add_mem mV hmem he
        simpa only [sub_add_cancel] using this
      exact (IsLocalRing.maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one mV).mpr h1)
    intro y _
    have hq0 : (Submodule.Quotient.mk y : M ⧸ N) = 0 := by
      have h0 : (1 - e) • (Submodule.Quotient.mk y : M ⧸ N) = 0 := by
        rw [sub_smul, one_smul, hfix _ trivial, sub_self]
      obtain ⟨u, hu⟩ := hunit
      have h1 := congrArg (fun z : M ⧸ N => (u⁻¹ : Vˣ).val • z) h0
      simpa only [smul_zero, ← mul_smul, ← hu, Units.inv_mul, one_smul] using h1
    exact (Submodule.Quotient.mk_eq_zero N).mp hq0
  -- Linear independence over `V` by factoring out the minimal power of `π`
  have hli : LinearIndependent V x := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    by_contra hne
    have hex_nz : ∃ i : Fin d, c i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne hall
    let nz : Finset (Fin d) := Finset.univ.filter (fun i => c i ≠ 0)
    have hnz_ne : nz.Nonempty := by
      obtain ⟨i, hi⟩ := hex_nz
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hfac : ∀ i : Fin d, c i ≠ 0 → ∃ (k : ℕ) (u : Vˣ), c i = (u : V) * π ^ k :=
      fun i hi => uniformizer_factorization π hm hsep hi
    let val : Fin d → ℕ := fun i => if h : c i ≠ 0 then (hfac i h).choose else 0
    have hval_spec : ∀ i : Fin d, (h : c i ≠ 0) →
        ∃ u : Vˣ, c i = (u : V) * π ^ (val i) := fun i h => by
      simpa only [val, dite_eq_left h] using (hfac i h).choose_spec
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image nz val hnz_ne
    let r := val j₀
    have hc_div : ∀ i : Fin d, ∃ c' : V, c i = π ^ r * c' := fun i => by
      by_cases hi : c i = 0
      · exact ⟨0, by rw [hi, mul_zero]⟩
      · obtain ⟨u, hu⟩ := hval_spec i hi
        have hle : r ≤ val i := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        refine ⟨(u : V) * π ^ (val i - r), ?_⟩
        rw [hu, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hle]
    choose c' hc' using hc_div
    have hsum' : π ^ r • (∑ i : Fin d, c' i • x i) = 0 := by
      rw [Finset.smul_sum]
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_smul, ← hc' i]
    have hπr : π ^ r ≠ 0 := by
      by_cases hr0 : r = 0
      · rw [hr0, pow_zero]; exact one_ne_zero
      · have hπ0 : π ≠ 0 := by
          intro h0
          have hj0_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
          obtain ⟨u, hu⟩ := hval_spec j₀ hj0_ne
          rw [h0, zero_pow hr0, mul_zero] at hu
          exact hj0_ne hu
        exact pow_ne_zero r hπ0
    have hzero' : ∑ i : Fin d, c' i • x i = 0 :=
      (htf (π ^ r) _ hsum').resolve_left hπr
    have hmod : ∑ i : Fin d, (Ideal.Quotient.mk mV (c' i)) • b i = 0 := by
      have hmk0 := congrArg mkQ hzero'
      rw [map_sum, map_zero] at hmk0
      rw [← hmk0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx_mk i]
      exact (map_smulₛₗ mkS (c' i) (x i)).symm
    have hcoeff0 : ∀ i : Fin d, Ideal.Quotient.mk mV (c' i) = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent _ hmod
    have hj0_mem : c' j₀ ∈ mV := (Ideal.Quotient.eq_zero_iff_mem).mp (hcoeff0 j₀)
    have hj0_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
    obtain ⟨u, hu⟩ := hval_spec j₀ hj0_ne
    have hcj0_eq : c' j₀ = (u : V) := by
      have heq : π ^ r * c' j₀ = π ^ r * (u : V) := by
        rw [← hc' j₀, hu, mul_comm]
      exact mul_left_cancel₀ hπr heq
    rw [hcj0_eq] at hj0_mem
    exact (IsLocalRing.notMem_maximalIdeal.mpr u.isUnit) hj0_mem
  exact Module.Basis.mk hli hspan

/-- Abstract DVR specialization lemma: if `V` is a local domain with principal separated
maximal ideal `(π)` and `toFgr : V →+* Fgr` identifies `V / (π) ≃ Fgr`, while `specGen : C_P →+* Tgen`
identifies `C_P / π C_P ≃ Tgen` semilinearly for a finite torsion-free `V`-algebra `C_P`, then
`C_P` has a `V`-basis and `Tgen` has an `Fgr`-basis of the exact same finite cardinality `d`. -/
theorem dvr_special_fiber_bases {V C_P Fgr Tgen : Type}
    [CommRing V] [IsDomain V] [IsLocalRing V]
    [CommRing C_P] [Algebra V C_P] [Module.Finite V C_P]
    [Field Fgr] [CommRing Tgen] [Algebra Fgr Tgen]
    (htf : ∀ (v : V) (x : C_P), v • x = 0 → v = 0 ∨ x = 0)
    (π : V) (hmV : IsLocalRing.maximalIdeal V = Ideal.span ({π} : Set V))
    (hsepV : ∀ v : V, (∀ k : ℕ, π ^ k ∣ v) → v = 0)
    (toFgr : V →+* Fgr) (htoFgr_surj : Function.Surjective toFgr)
    (htoFgr_ker : RingHom.ker toFgr = IsLocalRing.maximalIdeal V)
    (specGen : C_P →+* Tgen) (hspec_surj : Function.Surjective specGen)
    (hspec_smul : ∀ (v : V) (x : C_P), specGen (v • x) = toFgr v • specGen x)
    (hspec_ker : ∀ x : C_P, specGen x = 0 ↔ ∃ y : C_P, x = π • y) :
    ∃ d : ℕ, Nonempty (Module.Basis (Fin d) V C_P) ∧ Nonempty (Module.Basis (Fin d) Fgr Tgen) := by
  classical
  let mV := IsLocalRing.maximalIdeal V
  let _ : Field (V ⧸ mV) := Ideal.Quotient.field mV
  let Mbar := C_P ⧸ (mV • (⊤ : Submodule V C_P))
  let d := Module.finrank (V ⧸ mV) Mbar
  let bCP : Module.Basis (Fin d) V C_P := dvr_finite_torsionFree_basis htf π hmV hsepV
  have hmem_mV_top : ∀ x : C_P, x ∈ mV • (⊤ : Submodule V C_P) ↔ ∃ y : C_P, x = π • y := by
    intro x
    constructor
    · intro hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro v hv y _
        change v ∈ IsLocalRing.maximalIdeal V at hv
        rw [hmV, Ideal.mem_span_singleton] at hv
        rcases hv with ⟨w, rfl⟩
        exact ⟨w • y, by rw [mul_smul]⟩
      · rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
        exact ⟨z₁ + z₂, (smul_add π z₁ z₂).symm⟩
    · rintro ⟨y, rfl⟩
      have hπ : π ∈ mV := by
        change π ∈ IsLocalRing.maximalIdeal V
        rw [hmV]; exact Ideal.subset_span rfl
      exact Submodule.smul_mem_smul hπ trivial
  have hspec_ker' : ∀ x : C_P, specGen x = 0 ↔ x ∈ mV • (⊤ : Submodule V C_P) := fun x =>
    (hspec_ker x).trans (hmem_mV_top x).symm
  let σHom : (V ⧸ mV) →+* Fgr :=
    Ideal.Quotient.lift mV toFgr (fun v hv => by rw [← RingHom.mem_ker, htoFgr_ker]; exact hv)
  have hσ_bi : Function.Bijective σHom := by
    constructor
    · intro a b hab
      obtain ⟨v₁, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨v₂, rfl⟩ := Ideal.Quotient.mk_surjective b
      have h0 : toFgr (v₁ - v₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hab
      have hmem : v₁ - v₂ ∈ mV := by
        change v₁ - v₂ ∈ IsLocalRing.maximalIdeal V
        rwa [← htoFgr_ker, RingHom.mem_ker]
      exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    · intro y
      obtain ⟨v, rfl⟩ := htoFgr_surj y
      exact ⟨Ideal.Quotient.mk mV v, rfl⟩
  let σ : (V ⧸ mV) ≃+* Fgr := RingEquiv.ofBijective σHom hσ_bi
  have hσ_mk : ∀ v : V, σ (Ideal.Quotient.mk mV v) = toFgr v := fun _ => rfl
  let mkQ : C_P →ₗ[V] Mbar := Submodule.mkQ (mV • (⊤ : Submodule V C_P))
  have heGen_wd : ∀ y₁ y₂ : C_P, mkQ y₁ = mkQ y₂ → specGen y₁ = specGen y₂ := by
    intro y₁ y₂ h
    rw [← sub_eq_zero, ← map_sub, hspec_ker']
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change mkQ (y₁ - y₂) = 0
    rw [map_sub, h, sub_self]
  let eGenFun : Mbar → Tgen := fun z => specGen (Submodule.mkQ_surjective _ z).choose
  have heGen_mk : ∀ x : C_P, eGenFun (mkQ x) = specGen x := fun x =>
    heGen_wd _ _ (Submodule.mkQ_surjective _ (mkQ x)).choose_spec
  have heGen_add : ∀ z₁ z₂ : Mbar, eGenFun (z₁ + z₂) = eGenFun z₁ + eGenFun z₂ := by
    intro z₁ z₂
    obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective _ z₁
    obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective _ z₂
    change eGenFun (mkQ x₁ + mkQ x₂) = _
    rw [← map_add, heGen_mk, heGen_mk, heGen_mk, map_add]
  have heGen_smul : ∀ (a : V ⧸ mV) (z : Mbar), eGenFun (a • z) = σ a • eGenFun z := by
    intro a z
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    have hsm : (Ideal.Quotient.mk mV v) • mkQ x = mkQ (v • x) := rfl
    rw [hsm, heGen_mk, heGen_mk, hσ_mk, hspec_smul]
  have heGen_inj : Function.Injective eGenFun := by
    intro z₁ z₂ h
    obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective _ z₁
    obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective _ z₂
    change mkQ x₁ = mkQ x₂
    rw [heGen_mk, heGen_mk] at h
    have hker : x₁ - x₂ ∈ mV • (⊤ : Submodule V C_P) :=
      (hspec_ker' _).mp (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.mp (by rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr hker)
  have heGen_surj : Function.Surjective eGenFun := by
    intro y
    obtain ⟨x, rfl⟩ := hspec_surj y
    exact ⟨mkQ x, heGen_mk x⟩
  let mkS : C_P →ₛₗ[Ideal.Quotient.mk mV] Mbar :=
    { toFun := mkQ, map_add' := mkQ.map_add, map_smul' := fun _ _ => rfl }
  have hMbar_fin : Module.Finite (V ⧸ mV) Mbar :=
    Module.Finite.of_surjective mkS (Submodule.mkQ_surjective _)
  let bMbar : Module.Basis (Fin d) (V ⧸ mV) Mbar := Module.finBasis (V ⧸ mV) Mbar
  let bTgen_fun : Fin d → Tgen := fun i => eGenFun (bMbar i)
  have hsum_map : ∀ (s : Finset (Fin d)) (g : Fin d → Mbar),
      eGenFun (∑ i ∈ s, g i) = ∑ i ∈ s, eGenFun (g i) := fun s g => by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : eGenFun 0 = 0 := by
        have := heGen_mk 0; rwa [map_zero, map_zero] at this
      simpa using h0
    | insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, heGen_add, ih]
  have hbTgen_li : LinearIndependent Fgr bTgen_fun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have heq : eGenFun (∑ i : Fin d, σ.symm (c i) • bMbar i) = eGenFun 0 := by
      rw [hsum_map]
      have h0 : eGenFun 0 = 0 := by
        have := heGen_mk 0; rwa [map_zero, map_zero] at this
      rw [h0, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [heGen_smul, RingEquiv.apply_symm_apply]
    have h0 := Fintype.linearIndependent_iff.mp bMbar.linearIndependent _ (heGen_inj heq)
    intro i
    exact σ.symm.injective ((h0 i).trans (map_zero _).symm)
  have hbTgen_span : ⊤ ≤ Submodule.span Fgr (Set.range bTgen_fun) := by
    intro y _
    obtain ⟨z, rfl⟩ := heGen_surj y
    rw [(bMbar.sum_repr z).symm, hsum_map]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [heGen_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨d, ⟨bCP⟩, ⟨Module.Basis.mk hbTgen_li hbTgen_span⟩⟩

/-! ### Finite module criterion from finitely many square-in-base algebra generators -/

theorem finite_of_fg_sq_mem {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (s : Finset B) (hs : Algebra.adjoin R (s : Set B) = ⊤)
    (hsq : ∀ b ∈ s, ∃ r : R, b ^ 2 = algebraMap R B r) :
    Module.Finite R B := by
  classical
  suffices hgen : ∀ (t : Finset B), (∀ b ∈ t, ∃ r : R, b ^ 2 = algebraMap R B r) →
      ∃ u : Finset B, Submodule.span R (u : Set B) = (Algebra.adjoin R (t : Set B)).toSubmodule by
    obtain ⟨u, hu⟩ := hgen s hsq
    refine ⟨⟨u, ?_⟩⟩
    rw [hu, hs]
    rfl
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨{1}, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro x hx
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      rw [hx]; exact Subalgebra.one_mem _
    · intro x hx
      rw [Subalgebra.mem_toSubmodule, Finset.coe_empty, Algebra.adjoin_empty] at hx
      obtain ⟨r, rfl⟩ := hx
      change algebraMap R B r ∈ Submodule.span R _
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self 1)))
  | insert b t hbt ih =>
    intro ht
    obtain ⟨u, hu⟩ := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
    obtain ⟨r₀, hr₀⟩ := ht b (Finset.mem_insert_self b t)
    let u' : Finset B := u ∪ u.image (b * ·)
    have hA_le : Algebra.adjoin R (t : Set B) ≤ Algebra.adjoin R ((insert b t : Finset B) : Set B) :=
      Algebra.adjoin_mono (by simp)
    have hb_mem : b ∈ Algebra.adjoin R ((insert b t : Finset B) : Set B) :=
      Algebra.subset_adjoin (by simp)
    have hu_in_At : ∀ x ∈ u, x ∈ Algebra.adjoin R (t : Set B) := fun x hx => by
      have : x ∈ Submodule.span R (u : Set B) := Submodule.subset_span (Finset.mem_coe.mpr hx)
      rwa [hu] at this
    refine ⟨u', le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro y hy
      rw [Finset.mem_coe, Finset.mem_union] at hy
      rcases hy with hyu | hyim
      · exact hA_le (hu_in_At y hyu)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyim
        exact Subalgebra.mul_mem _ hb_mem (hA_le (hu_in_At x hx))
    · let W : Submodule R B := Submodule.span R (u' : Set B)
      have hU_le_W : Submodule.span R (u : Set B) ≤ W :=
        Submodule.span_mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hx)))
      have hAt_le_W : ∀ z ∈ Algebra.adjoin R (t : Set B), z ∈ W := fun z hz =>
        hU_le_W (hu.symm ▸ hz)
      have hbU_le_W : ∀ z ∈ Algebra.adjoin R (t : Set B), b * z ∈ W := by
        intro z hz
        have hz' : z ∈ Submodule.span R (u : Set B) := hu.symm ▸ hz
        clear hz
        induction hz' using Submodule.span_induction with
        | mem x hx =>
          exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem (b * ·) (Finset.mem_coe.mp hx))))
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add x y _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
        | smul c x _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihx
      have hmul_W : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ * w₂ ∈ W := by
        intro w₁ hw₁ w₂ hw₂
        induction hw₁ using Submodule.span_induction with
        | mem g₁ hg₁ =>
          induction hw₂ using Submodule.span_induction with
          | mem g₂ hg₂ =>
            rw [Finset.mem_coe, Finset.mem_union] at hg₁ hg₂
            rcases hg₁ with h1 | h1 <;> rcases hg₂ with h2 | h2
            · exact hAt_le_W _ (Subalgebra.mul_mem _ (hu_in_At g₁ h1) (hu_in_At g₂ h2))
            · obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp h2
              rw [mul_left_comm]
              exact hbU_le_W _ (Subalgebra.mul_mem _ (hu_in_At g₁ h1) (hu_in_At x₂ hx₂))
            · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp h1
              rw [mul_assoc]
              exact hbU_le_W _ (Subalgebra.mul_mem _ (hu_in_At x₁ hx₁) (hu_in_At g₂ h2))
            · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp h2
              have heq : (b * x₁) * (b * x₂) = r₀ • (x₁ * x₂) := by
                rw [Algebra.smul_def, ← hr₀]; ring
              rw [heq]
              exact Submodule.smul_mem _ r₀
                (hAt_le_W _ (Subalgebra.mul_mem _ (hu_in_At x₁ hx₁) (hu_in_At x₂ hx₂)))
          | zero => rw [mul_zero]; exact Submodule.zero_mem _
          | add x y _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
          | smul c x _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihx
        | zero => rw [zero_mul]; exact Submodule.zero_mem _
        | add x y _ _ ihx ihy => rw [add_mul]; exact Submodule.add_mem _ ihx ihy
        | smul c x _ ihx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihx
      let Wsub : Subalgebra R B :=
        { __ := W
          one_mem' := hAt_le_W 1 (Subalgebra.one_mem _)
          mul_mem' := fun hx hy => hmul_W _ hx _ hy
          algebraMap_mem' := fun r => hAt_le_W _ (Subalgebra.algebraMap_mem _ r) }
      have hle : Algebra.adjoin R ((insert b t : Finset B) : Set B) ≤ Wsub := by
        rw [Algebra.adjoin_le_iff]
        intro y hy
        rw [Finset.mem_coe, Finset.mem_insert] at hy
        rcases hy with rfl | hyt
        · change y ∈ W
          simpa only [mul_one] using hbU_le_W 1 (Subalgebra.one_mem _)
        · exact hAt_le_W y (Algebra.subset_adjoin (Finset.mem_coe.mpr hyt))
      intro y hy
      exact hle hy

/-! ### Extended Rees algebras `R_A` and `C` for a subalgebra `A ⊆ S` containing `S^2` -/

variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

/-- The induced filtration `F^q A = A ∩ n^q` on a subalgebra `A ⊆ S`. -/
def subFilt (n : Ideal S) (A : Subalgebra K S) (q : ℕ) : Ideal A :=
  (n ^ q).comap A.val.toRingHom

instance subFilt_filtration (n : Ideal S) (A : Subalgebra K S) :
    Symbol.Filtration (subFilt n A) where
  zero := by
    ext a
    simp [subFilt]
  down := fun {_ _} h => Ideal.comap_mono (Ideal.pow_le_pow_right h)
  mul := fun {p q} => Ideal.mul_le.mpr fun x hx y hy => by
    change (x * y).val ∈ n ^ (p + q)
    rw [Subalgebra.coe_mul, pow_add]
    exact Ideal.mul_mem_mul hx hy

/-- The extended Rees ring `R_A = ∑ F^q A · t^{-q}` of `(A, F_A)`. -/
abbrev reesA (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S]
    (n : Ideal S) (A : Subalgebra K S) :=
  Family.Rees K (subFilt n A)

/-- The ordinary extended Rees ring `C = ∑ n^q · t^{-q}` of `(S, n)`. -/
abbrev reesS (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S]
    (n : Ideal S) :=
  Family.Rees K (Symbol.adic n)

/-- Canonical `K[t]`-algebra inclusion `R_A →ₐ[K[t]] C`. -/
def reesIncl (n : Ideal S) (A : Subalgebra K S) : reesA K n A →ₐ[Polynomial K] reesS K n :=
  let hpres : (Family.filtration K (subFilt n A)).Preserves
      (Family.filtration K (Symbol.adic n)) A.val :=
    fun _ _ hx => hx
  hpres.paramMap

theorem reesIncl_coeff (n : Ideal S) (A : Subalgebra K S) (r : reesA K n A) (i : ℤ) :
    (reesIncl n A r).val.coeff i = (r.val.coeff i).val := rfl

theorem reesIncl_injective (n : Ideal S) (A : Subalgebra K S) :
    Function.Injective (reesIncl n A) := by
  intro r₁ r₂ h
  apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
  have hi := congrArg (fun c : reesS K n => c.val.coeff i) h
  exact Subtype.ext hi

theorem reesIncl_t (n : Ideal S) (A : Subalgebra K S) :
    reesIncl n A (Family.t K (subFilt n A)) = Family.t K (Symbol.adic n) := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext i
  rw [reesIncl_coeff]
  change ((AddMonoidAlgebra.single (1 : ℤ) (1 : A)).coeff i).val =
    (AddMonoidAlgebra.single (1 : ℤ) (1 : S)).coeff i
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  split_ifs <;> rfl

/-- In characteristic 2, if `S^2 ⊆ A`, then EVERY element `c ∈ C` has `c ^ 2 ∈ R_A`! -/
theorem reesS_sq_mem_range [CharP K 2] (n : Ideal S) (A : Subalgebra K S)
    (hsq : ∀ s : S, s ^ 2 ∈ A) (c : reesS K n) :
    c ^ 2 ∈ Set.range (reesIncl n A) := by
  classical
  have h2S : (2 : S) = 0 := two_eq_zero_of_algebra (K := K) S
  have hsq_add : ∀ x y : AddMonoidAlgebra S ℤ, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    have h2L : (2 : AddMonoidAlgebra S ℤ) = 0 := by
      apply AddMonoidAlgebra.ext; ext i
      change (algebraMap S (AddMonoidAlgebra S ℤ) 2).coeff i = 0
      rw [h2S, map_zero]; rfl
    calc
      (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2L, zero_mul, add_zero]
  have hsq_sum : ∀ (t : Finset ℤ) (f : ℤ → AddMonoidAlgebra S ℤ),
      (∑ i ∈ t, f i) ^ 2 = ∑ i ∈ t, (f i) ^ 2 := fun t f => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, hsq_add, ih]
  let rVal : AddMonoidAlgebra A ℤ :=
    ∑ i ∈ c.val.coeff.support,
      AddMonoidAlgebra.single (2 * i) (⟨(c.val.coeff i) ^ 2, hsq (c.val.coeff i)⟩ : A)
  have hr_mem : ∀ j : ℤ, rVal.coeff j ∈ subFilt n A (-j).toNat := by
    intro j
    change (∑ i ∈ c.val.coeff.support,
      AddMonoidAlgebra.single (2 * i) (⟨(c.val.coeff i) ^ 2, hsq (c.val.coeff i)⟩ : A)).coeff j ∈
        subFilt n A (-j).toNat
    rw [NatGrading.coeff_finset_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hji
    · subst hji
      change (c.val.coeff i) ^ 2 ∈ n ^ (-(2 * i)).toNat
      have hci : c.val.coeff i ∈ n ^ (-i).toNat := c.property i
      have hpow : (c.val.coeff i) ^ 2 ∈ (n ^ (-i).toNat) ^ 2 :=
        by rw [sq, sq]; exact Ideal.mul_mem_mul hci hci
      rw [← pow_mul] at hpow
      have hnat : (-(2 * i)).toNat = (-i).toNat * 2 := by omega
      rwa [hnat]
    · exact Ideal.zero_mem _
  refine ⟨⟨rVal, hr_mem⟩, ?_⟩
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext j
  rw [reesIncl_coeff, Subalgebra.coe_pow]
  have hc_sum : c.val = ∑ i ∈ c.val.coeff.support, AddMonoidAlgebra.single i (c.val.coeff i) :=
    (AddMonoidAlgebra.sum_coeff_single c.val).symm
  conv_rhs => rw [hc_sum, hsq_sum, NatGrading.coeff_finset_sum]
  change (rVal.coeff j).val = _
  rw [NatGrading.coeff_finset_sum, NatGrading.subalgebra_coe_finset_sum A]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sq, AddMonoidAlgebra.single_mul_single]
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply, show i + i = 2 * i by ring]
  split_ifs
  · exact sq (c.val.coeff i)
  · rfl

/-- The `R_A`-algebra structure on `C` via `reesIncl n A`. -/
@[instance_reducible]
def reesSAlgebraOverA (n : Ideal S) (A : Subalgebra K S) : Algebra (reesA K n A) (reesS K n) :=
  (reesIncl n A).toRingHom.toAlgebra

/-- `C` is integral over `R_A` whenever `S^2 ⊆ A`. -/
theorem reesS_isIntegral [CharP K 2] (n : Ideal S) (A : Subalgebra K S) (hsq : ∀ s : S, s ^ 2 ∈ A) :
    letI := reesSAlgebraOverA n A
    Algebra.IsIntegral (reesA K n A) (reesS K n) := by
  let _ := reesSAlgebraOverA n A
  refine ⟨fun c => ?_⟩
  by_cases hnt : Nontrivial (reesA K n A)
  · obtain ⟨r, hr⟩ := reesS_sq_mem_range n A hsq c
    refine ⟨Polynomial.X ^ 2 - Polynomial.C r, ?_, ?_⟩
    · exact (Polynomial.monic_X_pow 2).sub_of_left
        (by rw [Polynomial.degree_X_pow]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide))
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change c ^ 2 - reesIncl n A r = 0
      rw [hr, sub_self]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h10 : (1 : reesA K n A) = 0 := Subsingleton.elim 1 0
    have hc0 : c = 0 := by
      have h10S : (1 : reesS K n) = 0 := by
        simpa only [map_one, map_zero] using congrArg (reesIncl n A) h10
      rw [← mul_one c, h10S, mul_zero]
    rw [hc0]; exact isIntegral_zero

/-- `S` is a finite `A`-module whenever `S` is finite-type over `K` and `S^2 ⊆ A`. -/
theorem subalgebra_finite_of_sq_mem [Algebra.FiniteType K S] (A : Subalgebra K S)
    (hsq : ∀ s : S, s ^ 2 ∈ A) : Module.Finite A S := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType K S›.out
  have hmem : ∀ x : S, x ∈ Algebra.adjoin A (s : Set S) := by
    intro x
    have hx : x ∈ Algebra.adjoin K (s : Set S) := by rw [hs]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin hy
    | algebraMap c =>
      have hc : algebraMap K S c = algebraMap A S (algebraMap K A c) := rfl
      rw [hc]; exact Subalgebra.algebraMap_mem _ _
    | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
    | mul y z _ _ hy hz => exact Subalgebra.mul_mem _ hy hz
  refine finite_of_fg_sq_mem s (eq_top_iff.mpr fun x _ => hmem x)
    (fun b _ => ⟨⟨b ^ 2, hsq b⟩, rfl⟩)

/-- `C` is a finite `R_A`-module whenever `S` is finite-type over `K` and `S^2 ⊆ A`
(`baseline/cohomology.tex` L2573–2574). -/
theorem reesS_finite [CharP K 2] [Algebra.FiniteType K S] (n : Ideal S) (A : Subalgebra K S)
    (hsq : ∀ s : S, s ^ 2 ∈ A) :
    letI := reesSAlgebraOverA n A
    Module.Finite (reesA K n A) (reesS K n) := by
  classical
  let _ := reesSAlgebraOverA n A
  let _ : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType K S›.out
  obtain ⟨g, hg⟩ := Ideal.fg_of_isNoetherianRing n
  let mon0 : S → reesS K n := fun x => Family.mon K (Symbol.adic n) 0 x (by simp)
  let lift1 : {x : S // x ∈ n} → reesS K n :=
    fun x => Family.liftTerm K (Symbol.adic n) 1 x.val (by simp)
  have hg_sub : ∀ x ∈ g, x ∈ n := fun x hx => by
    rw [← hg]; exact Ideal.subset_span (Finset.mem_coe.mpr hx)
  let gen : Finset (reesS K n) :=
    s.image mon0 ∪ g.attach.image fun x => lift1 ⟨x.val, hg_sub x.val x.property⟩
  let B : Subalgebra (reesA K n A) (reesS K n) := Algebra.adjoin (reesA K n A) (gen : Set (reesS K n))
  have hmon0_mem : ∀ x : S, mon0 x ∈ B := by
    intro x
    have hx : x ∈ Algebra.adjoin K (s : Set S) := by rw [hs]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem mon0 hy)))
    | algebraMap c =>
      have hc : mon0 (algebraMap K S c) =
          algebraMap (reesA K n A) (reesS K n) (algebraMap K (reesA K n A) c) := by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; ext i
        change (AddMonoidAlgebra.single (0 : ℤ) (algebraMap K S c)).coeff i =
          (reesIncl n A (algebraMap K (reesA K n A) c)).val.coeff i
        rw [reesIncl_coeff]
        have h1 : (algebraMap K (reesA K n A) c).val =
            AddMonoidAlgebra.single (0 : ℤ) (algebraMap K A c) := by
          rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul]
          change c • AddMonoidAlgebra.single (0 : ℤ) (1 : A) = _
          rw [AddMonoidAlgebra.smul_single, Algebra.smul_def, mul_one]
        rw [h1, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, Finsupp.single_apply]
        split_ifs <;> rfl
      rw [hc]; exact Subalgebra.algebraMap_mem B _
    | add y z _ _ hy hz =>
      have hadd : mon0 (y + z) = mon0 y + mon0 z := Subtype.ext (AddMonoidAlgebra.single_add 0 y z)
      rw [hadd]; exact Subalgebra.add_mem B hy hz
    | mul y z _ _ hy hz =>
      have hmul : mon0 (y * z) = mon0 y * mon0 z :=
        Subtype.ext (AddMonoidAlgebra.single_mul_single (0 : ℤ) 0 y z).symm
      rw [hmul]; exact Subalgebra.mul_mem B hy hz
  have ht_mem : Family.t K (Symbol.adic n) ∈ B := by
    rw [← reesIncl_t n A]
    exact Subalgebra.algebraMap_mem B (Family.t K (subFilt n A))
  have hlift_mem : ∀ (q : ℕ) (x : S) (hx : x ∈ n ^ q),
      Family.liftTerm K (Symbol.adic n) q x hx ∈ B := by
    intro q
    induction q with
    | zero =>
      intro x hx
      have heq : Family.liftTerm K (Symbol.adic n) 0 x hx = mon0 x :=
        Subtype.ext (by simp [Family.liftTerm_val, mon0, Family.mon_val])
      rw [heq]; exact hmon0_mem x
    | succ k ih =>
      intro x hx
      have hmul_step : ∀ z : S, z ∈ n ^ k * n →
          z ∈ n ^ (k + 1) ∧ ∀ hz : z ∈ n ^ (k + 1), Family.liftTerm K (Symbol.adic n) (k + 1) z hz ∈ B := by
        intro z hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro a ha b hb
          refine ⟨by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb, ?_⟩
          have hb_span : b ∈ Ideal.span (g : Set S) := by rwa [hg]
          clear hb
          induction hb_span using Submodule.span_induction with
          | mem y hy =>
            intro hmem
            have hmul : Family.liftTerm K (Symbol.adic n) (k + 1) (a * y) hmem =
                Family.liftTerm K (Symbol.adic n) k a ha * lift1 ⟨y, hg_sub y hy⟩ :=
              (Family.liftTerm_mul K (Symbol.adic n) ha (by simp [hg_sub y hy])).symm
            rw [hmul]
            exact Subalgebra.mul_mem B (ih a ha)
              (Algebra.subset_adjoin (Finset.mem_coe.mpr
                (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩))))
          | zero =>
            intro hmem
            have hz0 : Family.liftTerm K (Symbol.adic n) (k + 1) (a * 0) hmem = 0 := by
              apply Subtype.ext
              rw [Family.liftTerm_val, mul_zero]; simp
            rw [hz0]; exact Subalgebra.zero_mem B
          | add y₁ y₂ hy₁ hy₂ ihy₁ ihy₂ =>
            intro hmem
            have h1 : y₁ ∈ n := by rw [← hg]; exact hy₁
            have h2 : y₂ ∈ n := by rw [← hg]; exact hy₂
            have hm1 : a * y₁ ∈ n ^ (k + 1) := by rw [pow_succ]; exact Ideal.mul_mem_mul ha h1
            have hm2 : a * y₂ ∈ n ^ (k + 1) := by rw [pow_succ]; exact Ideal.mul_mem_mul ha h2
            have hadd : Family.liftTerm K (Symbol.adic n) (k + 1) (a * (y₁ + y₂)) hmem =
                Family.liftTerm K (Symbol.adic n) (k + 1) (a * y₁) hm1 +
                Family.liftTerm K (Symbol.adic n) (k + 1) (a * y₂) hm2 := by
              apply Subtype.ext
              simp only [Family.liftTerm_val, Subalgebra.coe_add, mul_add,
                AddMonoidAlgebra.single_add]
            rw [hadd]; exact Subalgebra.add_mem B (ihy₁ hm1) (ihy₂ hm2)
          | smul s₀ y hy ihy =>
            intro hmem
            have h1 : y ∈ n := by rw [← hg]; exact hy
            have hm1 : a * y ∈ n ^ (k + 1) := by rw [pow_succ]; exact Ideal.mul_mem_mul ha h1
            have hsmul : Family.liftTerm K (Symbol.adic n) (k + 1) (a * (s₀ • y)) hmem =
                mon0 s₀ * Family.liftTerm K (Symbol.adic n) (k + 1) (a * y) hm1 := by
              apply Subtype.ext
              simp only [Family.liftTerm_val, Subalgebra.coe_mul, mon0, Family.mon_val,
                AddMonoidAlgebra.single_mul_single, zero_add, smul_eq_mul]
              congr 1; ring
            rw [hsmul]; exact Subalgebra.mul_mem B (hmon0_mem s₀) (ihy hm1)
        · rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
          refine ⟨Ideal.add_mem _ hu1 hv1, fun hmem => ?_⟩
          have hadd : Family.liftTerm K (Symbol.adic n) (k + 1) (u + v) hmem =
              Family.liftTerm K (Symbol.adic n) (k + 1) u hu1 +
              Family.liftTerm K (Symbol.adic n) (k + 1) v hv1 :=
            Family.liftTerm_add K (Symbol.adic n) hu1 hv1
          rw [hadd]; exact Subalgebra.add_mem B (hu2 hu1) (hv2 hv1)
      exact (hmul_step x (by rwa [← pow_succ])).2 hx
  have hall : ∀ c : reesS K n, c ∈ B := by
    intro c
    induction c using Family.induction (K := K) (W := Symbol.adic n) with
    | zero => exact Subalgebra.zero_mem B
    | add x y hx hy => exact Subalgebra.add_mem B hx hy
    | term i x hx =>
      by_cases hi : 0 ≤ i
      · have heq : Family.mon K (Symbol.adic n) i x hx =
            mon0 x * (Family.t K (Symbol.adic n)) ^ i.toNat := by
          apply Subtype.ext
          rw [Subalgebra.coe_mul, NatGrading.t_pow_val_gen]
          dsimp only [mon0]
          rw [Family.mon_val, Family.mon_val, AddMonoidAlgebra.single_mul_single, zero_add,
            mul_one, Int.toNat_of_nonneg hi]
        rw [heq]
        exact Subalgebra.mul_mem B (hmon0_mem x) (Subalgebra.pow_mem B ht_mem i.toNat)
      · have hq : -((-i).toNat : ℤ) = i := by omega
        have heq : Family.mon K (Symbol.adic n) i x hx =
            Family.liftTerm K (Symbol.adic n) (-i).toNat x hx :=
          Family.mon_congr K (Symbol.adic n) hq.symm rfl
        rw [heq]; exact hlift_mem (-i).toNat x hx
  refine finite_of_fg_sq_mem gen (eq_top_iff.mpr fun c _ => hall c) (fun c _ => ?_)
  obtain ⟨r, hr⟩ := reesS_sq_mem_range n A hsq c
  exact ⟨r, hr.symm⟩

/-- Both `C` and `R_A` are integral domains whenever `S` is a domain. -/
theorem reesS_isDomain [IsDomain S] (n : Ideal S) : IsDomain (reesS K n) :=
  Function.Injective.isDomain (reesS K n).val.toRingHom Subtype.val_injective

theorem reesA_isDomain [IsDomain S] (n : Ideal S) (A : Subalgebra K S) :
    IsDomain (reesA K n A) :=
  Function.Injective.isDomain (reesA K n A).val.toRingHom Subtype.val_injective

/-- `C` is torsion-free over `K[t]` whenever `S` is a domain. -/
theorem reesS_torsionFree_poly [IsDomain S] (n : Ideal S) (p : Polynomial K) (c : reesS K n)
    (h : p • c = 0) : p = 0 ∨ c = 0 := by
  let _ := reesS_isDomain (K := K) n
  have hval : ∀ (q : Polynomial K) (k : ℕ),
      (algebraMap (Polynomial K) (reesS K n) q).val.coeff (k : ℤ) =
        algebraMap K S (q.coeff k) := by
    intro q k
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Polynomial.coeff_add, map_add, h₁, h₂]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul]
      have hX : (algebraMap (Polynomial K) (reesS K n) Polynomial.X) =
          Family.t K (Symbol.adic n) := Polynomial.eval₂_X _ _
      have hC : (algebraMap (Polynomial K) (reesS K n) (Polynomial.C a)).val =
          AddMonoidAlgebra.single (0 : ℤ) (algebraMap K S a) := by
        have hCe : algebraMap (Polynomial K) (reesS K n) (Polynomial.C a) =
            algebraMap K (reesS K n) a := Polynomial.eval₂_C _ _
        rw [hCe, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul]
        change a • AddMonoidAlgebra.single (0 : ℤ) (1 : S) = _
        rw [AddMonoidAlgebra.smul_single, Algebra.smul_def, mul_one]
      rw [hX, hC, NatGrading.t_pow_val_gen, AddMonoidAlgebra.single_mul_single, zero_add,
        mul_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hmk : m = k
      · subst hmk; simp
      · rw [ite_eq_right (by omega : (m : ℤ) ≠ (k : ℤ)), ite_eq_right hmk, map_zero]
  rw [Algebra.smul_def, mul_eq_zero] at h
  rcases h with hp | hc
  · left
    ext k
    have hk := congrArg (fun x : reesS K n => x.val.coeff (k : ℤ)) hp
    rw [hval p k] at hk
    exact (algebraMap K S).injective (hk.trans (map_zero _).symm)
  · exact Or.inr hc

/-- `C / (t) ≃ₐ[K] gr_n S`. -/
def reesS_mod_t_equiv_gr (n : Ideal S) :
    (reesS K n ⧸ Ideal.span ({Family.t K (Symbol.adic n)} : Set (reesS K n))) ≃ₐ[K]
      Symbol.Gr (Symbol.adic n) := by
  have hker : RingHom.ker (Family.special K (Symbol.adic n)).toRingHom =
      Ideal.span ({Family.t K (Symbol.adic n)} : Set (reesS K n)) := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact Family.special_zero K (Symbol.adic n) x
  exact (Ideal.quotientEquivAlgOfEq K hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (Family.special_surjective K (Symbol.adic n)))

/-- `R_A / (t) ≃ₐ[K] gr_F A`. -/
def reesA_mod_t_equiv_gr (n : Ideal S) (A : Subalgebra K S) :
    (reesA K n A ⧸ Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))) ≃ₐ[K]
      Symbol.Gr (subFilt n A) := by
  have hker : RingHom.ker (Family.special K (subFilt n A)).toRingHom =
      Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A)) := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact Family.special_zero K (subFilt n A) x
  exact (Ideal.quotientEquivAlgOfEq K hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (Family.special_surjective K (subFilt n A)))

/-! ### `(t)` is a height-1 prime of `R_A` and `(R_A)_{(t)}` is a DVR -/

theorem span_t_isPrime (n : Ideal S) (A : Subalgebra K S) [IsDomain (Symbol.Gr (subFilt n A))] :
    (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact Function.Injective.isDomain (reesA_mod_t_equiv_gr (K := K) n A).toRingHom
    (reesA_mod_t_equiv_gr (K := K) n A).injective

theorem t_A_ne_zero [Nontrivial S] (n : Ideal S) (A : Subalgebra K S) :
    Family.t K (subFilt n A) ≠ 0 := by
  intro h0
  have hc := congrArg (fun r : reesA K n A => (r.val.coeff 1).val) h0
  change ((AddMonoidAlgebra.single (1 : ℤ) (1 : A)).coeff 1).val = (0 : S) at hc
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
  exact one_ne_zero hc

theorem reesA_t_separated [IsDomain S] [Algebra.FiniteType K S] (n : Ideal S) (hn : n ≠ ⊤)
    (A : Subalgebra K S) (r : reesA K n A)
    (hdiv : ∀ k : ℕ, Family.t K (subFilt n A) ^ k ∣ r) : r = 0 := by
  let _ : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext i
  change (r.val.coeff i).val = 0
  refine CharTwo.adic_separated n hn fun m => ?_
  let k : ℕ := m + i.toNat
  obtain ⟨q, hq⟩ := hdiv k
  have hi : r.val.coeff i = q.val.coeff (i - (k : ℤ)) := by
    have := congrArg (fun x : reesA K n A => x.val.coeff i) hq
    rw [Subalgebra.coe_mul, NatGrading.t_pow_val_gen,
      mul_comm (AddMonoidAlgebra.single (k : ℤ) (1 : A)),
      NatGrading.coeff_mul_single_one_gen] at this
    exact this
  rw [hi]
  have hmem : (q.val.coeff (i - (k : ℤ))).val ∈ n ^ (-(i - (k : ℤ))).toNat :=
    q.property (i - (k : ℤ))
  exact Ideal.pow_le_pow_right (by omega : m ≤ (-(i - (k : ℤ))).toNat) hmem

/-- When `gr_F A` is a domain and `n ≠ ⊤`, `(t)` is a nonzero prime ideal of `R_A` of **height 1**:
every prime ideal strictly contained in `(t)` is `⊥`. -/
theorem span_t_height_one [IsDomain S] [Algebra.FiniteType K S] (n : Ideal S) (hn : n ≠ ⊤)
    (A : Subalgebra K S) [IsDomain (Symbol.Gr (subFilt n A))] :
    Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A)) ≠ ⊥ ∧
    ∀ Q : Ideal (reesA K n A), Q.IsPrime →
      Q < Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A)) → Q = ⊥ := by
  let tA := Family.t K (subFilt n A)
  have hne : Ideal.span ({tA} : Set (reesA K n A)) ≠ ⊥ := by
    intro hbot
    exact t_A_ne_zero (K := K) n A (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
  refine ⟨hne, fun Q hQ hQlt => eq_bot_iff.mpr fun r hr => ?_⟩
  have htQ : tA ∉ Q := fun h =>
    not_le_of_gt hQlt (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
  have hdvd : ∀ k : ℕ, tA ^ k ∣ r := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact one_dvd r
    | succ k ih =>
      rcases ih with ⟨q, rfl⟩
      have htkQ : tA ^ k ∉ Q := fun h => htQ (hQ.mem_of_pow_mem k h)
      have hqQ : q ∈ Q := (hQ.mem_or_mem hr).resolve_left htkQ
      have hqP : q ∈ Ideal.span ({tA} : Set (reesA K n A)) := le_of_lt hQlt hqQ
      rcases Ideal.mem_span_singleton.mp hqP with ⟨w, rfl⟩
      exact ⟨w, by rw [pow_succ]; ring⟩
  exact Ideal.mem_bot.mpr (reesA_t_separated n hn A r hdvd)

/-- Auxiliary separatedness of `π = algebraMap t_A` in `Localization.AtPrime (Ideal.span {t_A})`. -/
theorem localization_at_t_separated [IsDomain S] [Algebra.FiniteType K S] (n : Ideal S) (hn : n ≠ ⊤)
    (A : Subalgebra K S) [IsDomain (Symbol.Gr (subFilt n A))] :
    letI : (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).IsPrime :=
      span_t_isPrime n A
    ∀ v : Localization.AtPrime (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))),
      (∀ k : ℕ, (algebraMap (reesA K n A)
          (Localization.AtPrime (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))))
          (Family.t K (subFilt n A))) ^ k ∣ v) → v = 0 := by
  let tA := Family.t K (subFilt n A)
  let P : Ideal (reesA K n A) := Ideal.span ({tA} : Set (reesA K n A))
  let _ : P.IsPrime := span_t_isPrime n A
  have hP : P.IsPrime := span_t_isPrime n A
  let _ : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
  let V := Localization.AtPrime P
  let π : V := algebraMap (reesA K n A) V tA
  have hle : P.primeCompl ≤ nonZeroDivisors (reesA K n A) := fun _ hs =>
    mem_nonZeroDivisors_of_ne_zero (fun h0 => hs (h0.symm ▸ P.zero_mem))
  have hinj : Function.Injective (algebraMap (reesA K n A) V) :=
    IsLocalization.injective V hle
  have hV_surj : ∀ w : V, ∃ (r : reesA K n A) (s : P.primeCompl),
      w = IsLocalization.mk' (M := P.primeCompl) V r s := fun w => by
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.mk'_surjective (S := V) P.primeCompl w
    exact ⟨r, s, h.symm⟩
  intro v hdiv
  obtain ⟨r, s, rfl⟩ := hV_surj v
  have hr_div : ∀ k : ℕ, tA ^ k ∣ r := by
    intro k
    obtain ⟨u, hu⟩ := hdiv k
    obtain ⟨a, b, rfl⟩ := hV_surj u
    have hmul : algebraMap (reesA K n A) V (b.val * r) =
        algebraMap (reesA K n A) V (s.val * tA ^ k * a) := by
      have h1 := congrArg (fun z : V => algebraMap (reesA K n A) V s.val *
          (algebraMap (reesA K n A) V b.val * z)) hu
      simp only [map_mul, map_pow] at h1 ⊢
      have hs1 : algebraMap (reesA K n A) V s.val * IsLocalization.mk' V r s =
          algebraMap (reesA K n A) V r :=
        IsLocalization.mk'_spec' V r s
      have hb1 : algebraMap (reesA K n A) V b.val * IsLocalization.mk' V a b =
          algebraMap (reesA K n A) V a :=
        IsLocalization.mk'_spec' V a b
      calc
        algebraMap (reesA K n A) V b.val * algebraMap (reesA K n A) V r
            = algebraMap (reesA K n A) V b.val *
                (algebraMap (reesA K n A) V s.val * IsLocalization.mk' V r s) := by rw [hs1]
        _ = algebraMap (reesA K n A) V s.val *
              (algebraMap (reesA K n A) V b.val * IsLocalization.mk' V r s) := by ring
        _ = algebraMap (reesA K n A) V s.val *
              (algebraMap (reesA K n A) V b.val * (π ^ k * IsLocalization.mk' V a b)) := h1
        _ = algebraMap (reesA K n A) V s.val * π ^ k *
              (algebraMap (reesA K n A) V b.val * IsLocalization.mk' V a b) := by ring
        _ = algebraMap (reesA K n A) V s.val * (algebraMap (reesA K n A) V tA) ^ k *
              algebraMap (reesA K n A) V a := by rw [hb1]
    have heq : b.val * r = s.val * tA ^ k * a := hinj hmul
    have hdvd_br : tA ^ k ∣ b.val * r := ⟨s.val * a, by rw [heq]; ring⟩
    -- Since `P = (tA)` is prime and `b ∉ P`, induction on `k` yields `tA ^ k ∣ r`
    clear hmul heq a hu hdiv
    induction k generalizing r with
    | zero => rw [pow_zero]; exact one_dvd r
    | succ k ih =>
      have hd1 : tA ∣ b.val * r := dvd_trans ⟨tA ^ k, by rw [pow_succ']⟩ hdvd_br
      have hbrP : b.val * r ∈ P := Ideal.mem_span_singleton.mpr hd1
      have hrP : r ∈ P := (hP.mem_or_mem hbrP).resolve_left b.property
      rcases Ideal.mem_span_singleton.mp hrP with ⟨r', rfl⟩
      have hdvd' : tA ^ k ∣ b.val * r' := by
        rcases hdvd_br with ⟨q, hq⟩
        have hmul' : tA * (b.val * r') = tA * (tA ^ k * q) := by
          calc
            tA * (b.val * r') = b.val * (tA * r') := by ring
            _ = tA ^ (k + 1) * q := hq
            _ = tA * (tA ^ k * q) := by rw [pow_succ']; ring
        exact ⟨q, mul_left_cancel₀ (t_A_ne_zero (K := K) n A) hmul'⟩
      rcases ih r' hdvd' with ⟨w, hw⟩
      exact ⟨w, by rw [hw, pow_succ']; ring⟩
  rw [reesA_t_separated n hn A r hr_div, IsLocalization.mk'_zero]

/-- **DVR property (`cor:normalcone`):** When `gr_F A` is a domain and `n ≠ ⊤`,
`Localization.AtPrime (Ideal.span {t_A})` is a discrete valuation ring (`IsDiscreteValuationRing`)
with maximal ideal generated by `t_A` (`baseline/cohomology.tex` L2574–2575). -/
theorem localization_at_t_dvr [IsDomain S] [Algebra.FiniteType K S] (n : Ideal S) (hn : n ≠ ⊤)
    (A : Subalgebra K S) [IsDomain (Symbol.Gr (subFilt n A))] :
    letI : (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).IsPrime :=
      span_t_isPrime n A
    letI : IsDomain (Localization.AtPrime
        (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A)))) :=
      letI : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
      IsLocalization.isDomain_of_le_nonZeroDivisors
        (M := (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).primeCompl) _
        (fun _ hs => mem_nonZeroDivisors_of_ne_zero (fun h0 => hs (h0.symm ▸ Ideal.zero_mem _)))
    IsDiscreteValuationRing (Localization.AtPrime
      (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A)))) := by
  let tA := Family.t K (subFilt n A)
  let P : Ideal (reesA K n A) := Ideal.span ({tA} : Set (reesA K n A))
  let _ : P.IsPrime := span_t_isPrime n A
  let _ : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
  have hle : P.primeCompl ≤ nonZeroDivisors (reesA K n A) := fun _ hs =>
    mem_nonZeroDivisors_of_ne_zero (fun h0 => hs (h0.symm ▸ P.zero_mem))
  let _ : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := P.primeCompl) _ hle
  let π : Localization.AtPrime P := algebraMap (reesA K n A) (Localization.AtPrime P) tA
  have hπ0 : π ≠ 0 := by
    intro h0
    exact t_A_ne_zero (K := K) n A
      (IsLocalization.injective (Localization.AtPrime P) hle (h0.trans (map_zero _).symm))
  have hm : IsLocalRing.maximalIdeal (Localization.AtPrime P) = Ideal.span ({π} : Set _) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P), Ideal.map_span, Set.image_singleton]
  exact isDiscreteValuationRing_of_uniformizer π hπ0 hm (localization_at_t_separated n hn A)

/-! ### Localization of `C` at `(t)`, rank comparison, and generic reducedness (`cor:normalcone`) -/

/-- Canonical `K`-algebra map `gr_F A →ₐ[K] gr_n S` induced by `A ⊆ S`. -/
def grIncl (n : Ideal S) (A : Subalgebra K S) :
    Symbol.Gr (subFilt n A) →ₐ[K] Symbol.Gr (Symbol.adic n) :=
  let pieces : Symbol.OnPieces (subFilt n A) (Symbol.Gr (Symbol.adic n)) :=
    { val := fun q a ha => Symbol.term (Symbol.adic n) q a.val ha
      add := fun _ _ _ ha hb => (Symbol.term_add (Symbol.adic n) ha hb).symm
      kill := fun _ _ ha h1 => (Symbol.term_eq_zero_iff (Symbol.adic n) ha).mpr h1 }
  { __ := Symbol.ringOfTerms pieces.lift
      (by
        rw [← Symbol.term_one (subFilt n A) (Symbol.mem_zero _ _), pieces.lift_term]
        exact Symbol.term_one (Symbol.adic n) (Symbol.mem_zero _ _))
      (fun i j x y hx hy => by
        rw [Symbol.term_mul, pieces.lift_term, pieces.lift_term, pieces.lift_term]
        exact (Symbol.term_mul (Symbol.adic n) hx hy).symm)
    commutes' := fun c => by
      change pieces.lift (algebraMap K (Symbol.Gr (subFilt n A)) c) = _
      rw [Symbol.gr_algebraMap, pieces.lift_term]
      exact (Symbol.gr_algebraMap (Symbol.adic n) (K := K) c).symm }

theorem grIncl_term (n : Ideal S) (A : Subalgebra K S) {q : ℕ} {a : A} (ha : a ∈ subFilt n A q) :
    grIncl n A (Symbol.term (subFilt n A) q a ha) = Symbol.term (Symbol.adic n) q a.val ha :=
  Symbol.OnPieces.lift_term _ q a ha

theorem grIncl_injective (n : Ideal S) (A : Subalgebra K S) :
    Function.Injective (grIncl n A) := by
  have hproj : ∀ (q : ℕ) (z : Symbol.Gr (subFilt n A)),
      Symbol.proj (Symbol.adic n) q (grIncl n A z) = grIncl n A (Symbol.proj (subFilt n A) q z) := by
    intro q z
    induction z using Symbol.gr_induction (subFilt n A) with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | hom m a ha =>
      have ha' : a.val ∈ Symbol.adic n m := ha
      rw [grIncl_term n A ha]
      change Symbol.proj (Symbol.adic n) q (Symbol.term (Symbol.adic n) m a.val ha') = _
      rw [Symbol.proj_term, Symbol.proj_term]
      split_ifs with hqm
      · subst hqm; exact (grIncl_term n A ha).symm
      · rw [map_zero]
  refine (injective_iff_map_eq_zero _).mpr fun z hz => Symbol.gr_ext_zero (subFilt n A) fun q => ?_
  obtain ⟨p, rfl⟩ := Symbol.grMk_surjective (subFilt n A) z
  have hq := hproj q (Symbol.grMk (subFilt n A) p)
  rw [hz, map_zero, Symbol.proj_grMk, grIncl_term] at hq
  have hpq : ((p.val.coeff q).val) ∈ Symbol.adic n q := p.property q
  change (0 : Symbol.Gr (Symbol.adic n)) = Symbol.term (Symbol.adic n) q (p.val.coeff q).val hpq at hq
  rw [Symbol.proj_grMk, Symbol.term_eq_zero_iff]
  exact (Symbol.term_eq_zero_iff (Symbol.adic n) hpq).mp hq.symm

theorem grIncl_special (n : Ideal S) (A : Subalgebra K S) (r : reesA K n A) :
    grIncl n A (Family.special K (subFilt n A) r) =
      Family.special K (Symbol.adic n) (reesIncl n A r) := by
  induction r using Family.induction (K := K) (W := subFilt n A) with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | term i a ha =>
    by_cases hi : 0 < i
    · have ht1 : Family.t K (subFilt n A) ∣ Family.mon K (subFilt n A) i a ha := by
        refine ⟨Family.mon K (subFilt n A) (i - 1) a (by
          have h0 : (-(i - 1)).toNat = 0 := by omega
          rw [h0]; exact Symbol.mem_zero _ _), ?_⟩
        apply Subtype.ext
        rw [Subalgebra.coe_mul, Family.mon_val, Family.mon_val]
        change AddMonoidAlgebra.single i a =
          AddMonoidAlgebra.single (1 : ℤ) (1 : A) * AddMonoidAlgebra.single (i - 1) a
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1; omega
      have h1 : Family.special K (subFilt n A) (Family.mon K (subFilt n A) i a ha) = 0 :=
        (Family.special_zero K (subFilt n A) _).mpr ht1
      have h2 : Family.special K (Symbol.adic n)
          (reesIncl n A (Family.mon K (subFilt n A) i a ha)) = 0 := by
        rw [Family.special_zero, ← reesIncl_t n A]
        rcases ht1 with ⟨q, hq⟩
        exact ⟨reesIncl n A q, by rw [hq, map_mul]⟩
      rw [h1, map_zero, h2]
    · have hq : -((-i).toNat : ℤ) = i := by omega
      have hm1 : Family.mon K (subFilt n A) i a ha =
          Family.liftTerm K (subFilt n A) (-i).toNat a ha :=
        Family.mon_congr K (subFilt n A) hq.symm rfl
      have ha' : a.val ∈ Symbol.adic n (-i).toNat := ha
      have hm2 : reesIncl n A (Family.liftTerm K (subFilt n A) (-i).toNat a ha) =
          Family.liftTerm K (Symbol.adic n) (-i).toNat a.val ha' := by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; ext j
        rw [reesIncl_coeff, Family.liftTerm_val, Family.liftTerm_val,
          AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, Finsupp.single_apply]
        split_ifs <;> rfl
      rw [hm1, hm2, Family.special_lift, Family.special_lift, grIncl_term]

/-- The localization of `C = reesS K n` at `P.primeCompl` (where `P = (t_A)` in `R_A`). -/
abbrev reesSAtT (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S]
    (n : Ideal S) (A : Subalgebra K S)
    [hP : (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).IsPrime] :=
  Localization
    ((Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).primeCompl.map
      (reesIncl n A).toMonoidHom)

/-- The generic fiber `T_gen` of `gr_n S` over `Frac(gr_F A)` (localization of `gr_n S` at
nonzero elements of `gr_F A`). -/
abbrev tangentConeGeneric (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S]
    (n : Ideal S) (A : Subalgebra K S) :=
  Localization ((nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom)

/-- `FractionRing S` as an algebra over `FractionRing A`. -/
@[instance_reducible]
def fracSAlgebraOverFracA [IsDomain S] (A : Subalgebra K S) :
    Algebra (FractionRing A) (FractionRing S) :=
  (IsLocalization.map (M := nonZeroDivisors A) (T := nonZeroDivisors S)
    (FractionRing S) A.val.toRingHom
    (fun _ ha => Submonoid.mem_comap.mpr <| mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.ne_zero ha (Subtype.ext h0))).toAlgebra

theorem fracS_algebraMap_eq [IsDomain S] (A : Subalgebra K S) (a : A) :
    letI := fracSAlgebraOverFracA A
    algebraMap (FractionRing A) (FractionRing S) (algebraMap A (FractionRing A) a) =
      algebraMap S (FractionRing S) a.val :=
  IsLocalization.map_eq _ a

/-- `FractionRing (reesS K n)` as an algebra over `FractionRing (reesA K n A)`. -/
@[instance_reducible]
def fracReesSAlgebraOverFracReesA [IsDomain S] (n : Ideal S) (A : Subalgebra K S) :
    letI : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
    letI : IsDomain (reesS K n) := reesS_isDomain (K := K) n
    Algebra (FractionRing (reesA K n A)) (FractionRing (reesS K n)) :=
  letI : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
  letI : IsDomain (reesS K n) := reesS_isDomain (K := K) n
  (IsLocalization.map (M := nonZeroDivisors (reesA K n A)) (T := nonZeroDivisors (reesS K n))
    (FractionRing (reesS K n)) (reesIncl n A).toRingHom
    (fun _ hr => Submonoid.mem_comap.mpr <| mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.ne_zero hr (reesIncl_injective n A (h0.trans (map_zero _).symm)))).toAlgebra

theorem fracReesS_algebraMap_eq [IsDomain S] (n : Ideal S) (A : Subalgebra K S) (r : reesA K n A) :
    letI : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
    letI : IsDomain (reesS K n) := reesS_isDomain (K := K) n
    letI := fracReesSAlgebraOverFracReesA (K := K) n A
    algebraMap (FractionRing (reesA K n A)) (FractionRing (reesS K n))
        (algebraMap (reesA K n A) (FractionRing (reesA K n A)) r) =
      algebraMap (reesS K n) (FractionRing (reesS K n)) (reesIncl n A r) :=
  IsLocalization.map_eq _ r

/-- `reesSAtT K n A` as an algebra over `Localization.AtPrime (Ideal.span {t_A})`. -/
@[instance_reducible]
def reesSAtTAlgebraOverAAtT (n : Ideal S) (A : Subalgebra K S)
    [hP : (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).IsPrime] :
    Algebra (Localization.AtPrime (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))))
      (reesSAtT K n A) :=
  (IsLocalization.map
    (M := (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).primeCompl)
    (T := (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).primeCompl.map
      (reesIncl n A).toMonoidHom)
    (reesSAtT K n A) (reesIncl n A).toRingHom
    (fun s hs => Submonoid.mem_comap.mpr ⟨s, hs, rfl⟩)).toAlgebra

theorem reesSAtT_algebraMap_eq (n : Ideal S) (A : Subalgebra K S)
    [hP : (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).IsPrime]
    (r : reesA K n A) :
    letI := reesSAtTAlgebraOverAAtT (K := K) n A
    algebraMap (Localization.AtPrime (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))))
        (reesSAtT K n A)
        (algebraMap (reesA K n A) _ r) =
      algebraMap (reesS K n) (reesSAtT K n A) (reesIncl n A r) :=
  IsLocalization.map_eq _ r

theorem reesSAtT_algebraMap_mk' (n : Ideal S) (A : Subalgebra K S)
    [hP : (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).IsPrime]
    (r : reesA K n A)
    (s : (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).primeCompl) :
    letI := reesSAtTAlgebraOverAAtT (K := K) n A
    algebraMap (Localization.AtPrime (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))))
        (reesSAtT K n A)
        (IsLocalization.mk' (M := (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).primeCompl)
          (Localization.AtPrime (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A)))) r s) =
      IsLocalization.mk'
        (M := (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).primeCompl.map
          (reesIncl n A).toMonoidHom)
        (reesSAtT K n A) (reesIncl n A r)
        ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩ :=
  IsLocalization.map_mk' _ r s

/-- `tangentConeGeneric K n A` as an algebra over `FractionRing (Symbol.Gr (subFilt n A))`. -/
@[instance_reducible]
def tangentConeGenericAlgebra (n : Ideal S) (A : Subalgebra K S) :
    Algebra (FractionRing (Symbol.Gr (subFilt n A))) (tangentConeGeneric K n A) :=
  (IsLocalization.map
    (M := nonZeroDivisors (Symbol.Gr (subFilt n A)))
    (T := (nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom)
    (tangentConeGeneric K n A) (grIncl n A).toRingHom
    (fun x hx => Submonoid.mem_comap.mpr ⟨x, hx, rfl⟩)).toAlgebra

theorem tangentConeGeneric_algebraMap_eq (n : Ideal S) (A : Subalgebra K S)
    (x : Symbol.Gr (subFilt n A)) :
    letI := tangentConeGenericAlgebra (K := K) n A
    algebraMap (FractionRing (Symbol.Gr (subFilt n A))) (tangentConeGeneric K n A)
        (algebraMap (Symbol.Gr (subFilt n A)) _ x) =
      algebraMap (Symbol.Gr (Symbol.adic n)) (tangentConeGeneric K n A) (grIncl n A x) :=
  IsLocalization.map_eq _ x

/-- For `A ⊆ S` with `S^2 ⊆ A`, `Module.finrank (FractionRing (reesA K n A)) (FractionRing (reesS K n))`
equals `Module.finrank (FractionRing A) (FractionRing S)`. -/
theorem fracRees_finrank_eq_fracS_finrank [CharP K 2] [IsDomain S] [Algebra.FiniteType K S]
    (n : Ideal S) (A : Subalgebra K S) (hsq : ∀ s : S, s ^ 2 ∈ A) :
    letI : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
    letI : IsDomain (reesS K n) := reesS_isDomain (K := K) n
    letI := fracSAlgebraOverFracA A
    letI := fracReesSAlgebraOverFracReesA (K := K) n A
    Module.finrank (FractionRing (reesA K n A)) (FractionRing (reesS K n)) =
      Module.finrank (FractionRing A) (FractionRing S) := by
  classical
  let _ : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
  let _ : IsDomain (reesS K n) := reesS_isDomain (K := K) n
  let _ := fracSAlgebraOverFracA A
  let _ := fracReesSAlgebraOverFracReesA (K := K) n A
  have hAS_fin : Module.Finite A S := subalgebra_finite_of_sq_mem A hsq
  -- First show `FractionRing S` is finite-dimensional over `FractionRing A`
  have hFS_fin : Module.Finite (FractionRing A) (FractionRing S) := by
    obtain ⟨u, hu⟩ := hAS_fin.fg_top
    refine ⟨⟨u.image (algebraMap S (FractionRing S)), eq_top_iff.mpr fun y _ => ?_⟩⟩
    obtain ⟨s₁, s₂, hs₂, rfl⟩ := IsFractionRing.div_surjective S y
    have hs₂0 : s₂ ≠ 0 := nonZeroDivisors.ne_zero hs₂
    let a₂ : A := ⟨s₂ ^ 2, hsq s₂⟩
    have ha₂0 : a₂ ≠ 0 := fun h => pow_ne_zero 2 hs₂0 (congrArg Subtype.val h)
    have hmem : s₁ * s₂ ∈ Submodule.span A (u : Set S) := by rw [hu]; trivial
    -- Express `s₁ * s₂ / s₂^2` in `Submodule.span (FractionRing A) (u.image algebraMap)`
    have hspan_s : ∀ z : S, z ∈ Submodule.span A (u : Set S) →
        algebraMap S (FractionRing S) z ∈
          Submodule.span (FractionRing A) ((u.image (algebraMap S (FractionRing S)) : Finset _) : Set _) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x₁ x₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | smul a x _ hx =>
        have hsm : algebraMap S (FractionRing S) (a • x) =
            (algebraMap A (FractionRing A) a) • algebraMap S (FractionRing S) x := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1
          exact (fracS_algebraMap_eq A a).symm
        rw [hsm]; exact Submodule.smul_mem _ _ hx
    have hmul_eq : algebraMap S (FractionRing S) s₁ / algebraMap S (FractionRing S) s₂ =
        (algebraMap A (FractionRing A) a₂)⁻¹ • algebraMap S (FractionRing S) (s₁ * s₂) := by
      have hs₂F : algebraMap S (FractionRing S) s₂ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hs₂0
      have ha₂F : algebraMap (FractionRing A) (FractionRing S) (algebraMap A (FractionRing A) a₂) =
          (algebraMap S (FractionRing S) s₂) ^ 2 := by
        rw [fracS_algebraMap_eq]; exact map_pow _ s₂ 2
      rw [Algebra.smul_def, map_inv₀, ha₂F, map_mul]
      field_simp [hs₂F]
    rw [hmul_eq]
    exact Submodule.smul_mem _ _ (hspan_s (s₁ * s₂) hmem)
  -- Pick a `FractionRing A`-basis of `FractionRing S` and clear denominators to get elements of `S`
  let m := Module.finrank (FractionRing A) (FractionRing S)
  let bFS : Module.Basis (Fin m) (FractionRing A) (FractionRing S) :=
    Module.finBasis (FractionRing A) (FractionRing S)
  have hclear : ∀ i : Fin m, ∃ (s : S) (a : A), a ≠ 0 ∧
      algebraMap S (FractionRing S) s = (algebraMap A (FractionRing A) a) • bFS i := by
    intro i
    obtain ⟨s₁, s₂, hs₂, hdiv⟩ := IsFractionRing.div_surjective S (bFS i)
    have hs₂0 : s₂ ≠ 0 := nonZeroDivisors.ne_zero hs₂
    let a : A := ⟨s₂ ^ 2, hsq s₂⟩
    have ha0 : a ≠ 0 := fun h => pow_ne_zero 2 hs₂0 (congrArg Subtype.val h)
    refine ⟨s₁ * s₂, a, ha0, ?_⟩
    have hs₂F : algebraMap S (FractionRing S) s₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hs₂0
    have haF : algebraMap (FractionRing A) (FractionRing S) (algebraMap A (FractionRing A) a) =
        (algebraMap S (FractionRing S) s₂) ^ 2 := by
      rw [fracS_algebraMap_eq]; exact map_pow _ s₂ 2
    rw [Algebra.smul_def, haF, ← hdiv, map_mul]
    field_simp [hs₂F]
  choose s a ha0 hsa using hclear
  -- `algebraMap S (FractionRing S) ∘ s` is still a `FractionRing A`-basis of `FractionRing S`
  have hs_li : LinearIndependent (FractionRing A) (fun i : Fin m => algebraMap S (FractionRing S) (s i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum' : ∑ i : Fin m, (c i * algebraMap A (FractionRing A) (a i)) • bFS i = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsa i, mul_smul]
    have h0 := Fintype.linearIndependent_iff.mp bFS.linearIndependent _ hsum'
    intro i
    have hai : algebraMap A (FractionRing A) (a i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr (ha0 i)
    exact (mul_eq_zero.mp (h0 i)).resolve_right hai
  have hs_span : ∀ x : S, ∃ (d₀ : A) (c : Fin m → A), d₀ ≠ 0 ∧ d₀.val * x = ∑ i : Fin m, (c i).val * s i := by
    intro x
    let rep := bFS.repr (algebraMap S (FractionRing S) x)
    have hx_eq : algebraMap S (FractionRing S) x = ∑ i : Fin m, rep i • bFS i :=
      (bFS.sum_repr _).symm
    have hfrac : ∀ i : Fin m, ∃ (p q : A), q ≠ 0 ∧
        rep i * (algebraMap A (FractionRing A) (a i))⁻¹ =
          algebraMap A (FractionRing A) p / algebraMap A (FractionRing A) q := fun i => by
      obtain ⟨p, q, hq, heq⟩ := IsFractionRing.div_surjective A
        (rep i * (algebraMap A (FractionRing A) (a i))⁻¹)
      exact ⟨p, q, nonZeroDivisors.ne_zero hq, heq.symm⟩
    choose p q hq0 hpq using hfrac
    let D : A := ∏ i : Fin m, q i
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq0 i
    let c : Fin m → A := fun i => p i * ∏ j ∈ Finset.univ.erase i, q j
    refine ⟨D, c, hD0, ?_⟩
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_mul, map_sum]
    have hDF : algebraMap S (FractionRing S) D.val =
        algebraMap (FractionRing A) (FractionRing S) (algebraMap A (FractionRing A) D) :=
      (fracS_algebraMap_eq A D).symm
    rw [hDF, hx_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hai : algebraMap A (FractionRing A) (a i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr (ha0 i)
    have hqi : algebraMap A (FractionRing A) (q i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr (hq0 i)
    have hDsplit : algebraMap A (FractionRing A) D =
        algebraMap A (FractionRing A) (q i) *
          algebraMap A (FractionRing A) (∏ j ∈ Finset.univ.erase i, q j) := by
      rw [← map_mul, Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)]
    have hcF : algebraMap S (FractionRing S) (c i).val =
        algebraMap (FractionRing A) (FractionRing S) (algebraMap A (FractionRing A) (c i)) :=
      (fracS_algebraMap_eq A (c i)).symm
    rw [map_mul, hcF, hsa i, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul]
    congr 1
    apply congrArg (algebraMap (FractionRing A) (FractionRing S))
    have hci : algebraMap A (FractionRing A) (c i) =
        algebraMap A (FractionRing A) (p i) *
          algebraMap A (FractionRing A) (∏ j ∈ Finset.univ.erase i, q j) :=
      map_mul _ _ _
    have hrep : rep i = (algebraMap A (FractionRing A) (p i) / algebraMap A (FractionRing A) (q i)) *
        algebraMap A (FractionRing A) (a i) := by
      rw [← hpq i, mul_assoc, inv_mul_cancel₀ hai, mul_one]
    rw [hDsplit, hci, hrep]
    field_simp [hqi]
  -- Embed `s i` at Laurent degree 0 into `C` and show it forms a `FractionRing R_A`-basis of `FractionRing C`!
  let mon0S : S → reesS K n := fun x => Family.mon K (Symbol.adic n) 0 x (by simp)
  let mon0A : A → reesA K n A := fun x => Family.mon K (subFilt n A) 0 x (by simp [subFilt])
  let e : Fin m → FractionRing (reesS K n) := fun i =>
    algebraMap (reesS K n) (FractionRing (reesS K n)) (mon0S (s i))
  have he_li : LinearIndependent (FractionRing (reesA K n A)) e := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hfrac : ∀ i : Fin m, ∃ (r d : reesA K n A), d ≠ 0 ∧
        f i = algebraMap (reesA K n A) (FractionRing (reesA K n A)) r /
          algebraMap (reesA K n A) (FractionRing (reesA K n A)) d := fun i => by
      obtain ⟨r, d, hd, heq⟩ := IsFractionRing.div_surjective (reesA K n A) (f i)
      exact ⟨r, d, nonZeroDivisors.ne_zero hd, heq.symm⟩
    choose r d hd0 hrd using hfrac
    let D : reesA K n A := ∏ i : Fin m, d i
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd0 i
    let coeffR : Fin m → reesA K n A := fun i => r i * ∏ j ∈ Finset.univ.erase i, d j
    have hsumC : ∑ i : Fin m, reesIncl n A (coeffR i) * mon0S (s i) = 0 := by
      apply IsFractionRing.injective (reesS K n) (FractionRing (reesS K n))
      rw [map_zero, map_sum]
      have h0 := congrArg (fun z : FractionRing (reesS K n) =>
        algebraMap (reesA K n A) (FractionRing (reesA K n A)) D • z) hf
      rw [smul_zero, Finset.smul_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, smul_smul, Algebra.smul_def]
      have hinc : algebraMap (reesS K n) (FractionRing (reesS K n)) (reesIncl n A (coeffR i)) =
          algebraMap (FractionRing (reesA K n A)) (FractionRing (reesS K n))
            (algebraMap (reesA K n A) (FractionRing (reesA K n A)) (coeffR i)) :=
        (fracReesS_algebraMap_eq n A (coeffR i)).symm
      rw [hinc]
      congr 1
      apply congrArg (algebraMap (FractionRing (reesA K n A)) (FractionRing (reesS K n)))
      have hdi : algebraMap (reesA K n A) (FractionRing (reesA K n A)) (d i) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (reesA K n A) (FractionRing (reesA K n A)))).mpr
          (hd0 i)
      have hDsplit : algebraMap (reesA K n A) (FractionRing (reesA K n A)) D =
          algebraMap (reesA K n A) (FractionRing (reesA K n A)) (d i) *
            algebraMap (reesA K n A) (FractionRing (reesA K n A)) (∏ j ∈ Finset.univ.erase i, d j) := by
        rw [← map_mul, Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
      rw [hrd i, hDsplit, map_mul]
      field_simp [hdi]
    have hcoeffR0 : ∀ i : Fin m, coeffR i = 0 := by
      -- Compare Laurent coefficient `k : ℤ` in `S`
      have hcoeff_k : ∀ (k : ℤ) (i : Fin m), (coeffR i).val.coeff k = 0 := by
        intro k
        have hSk : ∑ i : Fin m, ((coeffR i).val.coeff k).val * s i = 0 := by
          have hk := congrArg (fun c : reesS K n => c.val.coeff k) hsumC
          rw [NatGrading.subalgebra_coe_finset_sum, NatGrading.coeff_finset_sum] at hk
          change ∑ i : Fin m, ((reesIncl n A (coeffR i) * mon0S (s i)).val).coeff k = 0 at hk
          rw [← hk]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs =>
            rw [Subalgebra.coe_mul]
            dsimp only [mon0S]
            rw [Family.mon_val]
          have hmul0 : ∀ (p : AddMonoidAlgebra S ℤ) (y : S),
              (p * AddMonoidAlgebra.single (0 : ℤ) y).coeff k = p.coeff k * y := fun p y => by
            rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
            simp_rw [Finsupp.sum]
            have hsupp : (AddMonoidAlgebra.single (0 : ℤ) y).coeff.support ⊆ {0} := by
              intro b hb
              rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hb
              by_cases hb0 : (0 : ℤ) = b
              · rw [← hb0]; exact Finset.mem_singleton_self 0
              · rw [ite_eq_right hb0] at hb; exact (hb rfl).elim
            have h1 : ∀ a ∈ p.coeff.support,
                ∑ b ∈ (AddMonoidAlgebra.single (0 : ℤ) y).coeff.support,
                  (if a + b = k then p.coeff a * (AddMonoidAlgebra.single (0 : ℤ) y).coeff b else 0) =
                if a = k then p.coeff a * y else 0 := fun a _ => by
              rw [Finset.sum_subset hsupp (fun b _ hb => by
                have hb0 := Finsupp.notMem_support_iff.mp hb
                rw [hb0, mul_zero, ite_self])]
              rw [Finset.sum_singleton, add_zero, AddMonoidAlgebra.coeff_single,
                Finsupp.single_eq_same]
            rw [Finset.sum_congr rfl h1]
            by_cases hkS : k ∈ p.coeff.support
            · rw [Finset.sum_eq_single k]
              · rw [ite_eq_left rfl]
              · intro a _ hak; rw [ite_eq_right hak]
              · intro hnot; exact (hnot hkS).elim
            · rw [Finsupp.notMem_support_iff.mp hkS, zero_mul]
              exact Finset.sum_eq_zero fun a ha => ite_eq_right (fun h : a = k => hkS (h ▸ ha))
          rw [hmul0, reesIncl_coeff]
        have hF0 : ∑ i : Fin m, (algebraMap A (FractionRing A) ((coeffR i).val.coeff k)) •
            algebraMap S (FractionRing S) (s i) = 0 := by
          have hmap := congrArg (algebraMap S (FractionRing S)) hSk
          rw [map_sum, map_zero] at hmap
          rw [← hmap]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, Algebra.smul_def, fracS_algebraMap_eq]
        have hli0 := Fintype.linearIndependent_iff.mp hs_li _ hF0
        intro i
        exact IsFractionRing.injective A (FractionRing A) ((hli0 i).trans (map_zero _).symm)
      intro i
      apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
      exact hcoeff_k k i
    intro i
    have hprod0 : ∏ j ∈ Finset.univ.erase i, d j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hd0 j
    have hri0 : r i = 0 := (mul_eq_zero.mp (hcoeffR0 i)).resolve_right hprod0
    rw [hrd i, hri0, map_zero, zero_div]
  have he_span : ⊤ ≤ Submodule.span (FractionRing (reesA K n A)) (Set.range e) := by
    let W := Submodule.span (FractionRing (reesA K n A)) (Set.range e)
    have hC_mem : ∀ c : reesS K n,
        algebraMap (reesS K n) (FractionRing (reesS K n)) c ∈ W := by
      intro c
      induction c using Family.induction (K := K) (W := Symbol.adic n) with
      | zero => rw [map_zero]; exact Submodule.zero_mem W
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem W hx hy
      | term i x hx =>
        obtain ⟨d₀, c₀, hd₀0, hdx⟩ := hs_span x
        let q : ℕ := (-i).toNat
        let tA := Family.t K (subFilt n A)
        let denom : reesA K n A := tA ^ q * mon0A d₀
        have hdenom0 : denom ≠ 0 := by
          refine mul_ne_zero (pow_ne_zero q (t_A_ne_zero (K := K) n A)) ?_
          intro h0
          have hc0 := congrArg (fun r : reesA K n A => r.val.coeff 0) h0
          dsimp only [mon0A] at hc0
          rw [Family.mon_val, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc0
          exact hd₀0 hc0
        let num : Fin m → reesA K n A := fun j =>
          Family.mon K (subFilt n A) (i + (q : ℤ)) (c₀ j) (by
            have h0 : (-(i + (q : ℤ))).toNat = 0 := by omega
            rw [h0]; exact Symbol.mem_zero _ _)
        have hmul_eq : reesIncl n A denom * Family.mon K (Symbol.adic n) i x hx =
            ∑ j : Fin m, reesIncl n A (num j) * mon0S (s j) := by
          apply Subtype.ext; apply AddMonoidAlgebra.ext; ext k
          rw [Subalgebra.coe_mul, NatGrading.subalgebra_coe_finset_sum, NatGrading.coeff_finset_sum]
          have hlhs : (reesIncl n A denom).val =
              AddMonoidAlgebra.single (q : ℤ) d₀.val := by
            rw [map_mul, map_pow, reesIncl_t, Subalgebra.coe_mul, NatGrading.t_pow_val_gen]
            have hma : (reesIncl n A (mon0A d₀)).val = AddMonoidAlgebra.single (0 : ℤ) d₀.val := by
              apply AddMonoidAlgebra.ext; ext z
              rw [reesIncl_coeff]
              dsimp only [mon0A]
              rw [Family.mon_val, AddMonoidAlgebra.coeff_single,
                AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
              split_ifs <;> rfl
            rw [hma, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
          rw [hlhs, Family.mon_val, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          have hrhs_term : ∀ j : Fin m,
              ((reesIncl n A (num j) * mon0S (s j)).val).coeff k =
                if i + (q : ℤ) = k then (c₀ j).val * s j else 0 := fun j => by
            have hnj : (reesIncl n A (num j)).val =
                AddMonoidAlgebra.single (i + (q : ℤ)) (c₀ j).val := by
              apply AddMonoidAlgebra.ext; ext z
              rw [reesIncl_coeff]
              dsimp only [num]
              rw [Family.mon_val, AddMonoidAlgebra.coeff_single,
                AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
              split_ifs <;> rfl
            rw [Subalgebra.coe_mul, hnj]
            dsimp only [mon0S]
            rw [Family.mon_val, AddMonoidAlgebra.single_mul_single, add_zero,
              AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          rw [Finset.sum_congr rfl fun j _ => hrhs_term j]
          have hcomm : (q : ℤ) + i = i + (q : ℤ) := add_comm _ _
          rw [hcomm]
          split_ifs
          · exact hdx
          · simp
        have hF_eq : algebraMap (reesS K n) (FractionRing (reesS K n))
              (Family.mon K (Symbol.adic n) i x hx) =
            ∑ j : Fin m, ((algebraMap (reesA K n A) (FractionRing (reesA K n A)) denom)⁻¹ *
              algebraMap (reesA K n A) (FractionRing (reesA K n A)) (num j)) • e j := by
          have hdF : algebraMap (reesA K n A) (FractionRing (reesA K n A)) denom ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective (reesA K n A) (FractionRing (reesA K n A)))).mpr
              hdenom0
          have h1 := congrArg (algebraMap (reesS K n) (FractionRing (reesS K n))) hmul_eq
          rw [map_mul, map_sum] at h1
          have hinc_d : algebraMap (reesS K n) (FractionRing (reesS K n)) (reesIncl n A denom) =
              algebraMap (FractionRing (reesA K n A)) (FractionRing (reesS K n))
                (algebraMap (reesA K n A) (FractionRing (reesA K n A)) denom) :=
            (fracReesS_algebraMap_eq n A denom).symm
          have h2 := congrArg (fun z : FractionRing (reesS K n) =>
            (algebraMap (reesA K n A) (FractionRing (reesA K n A)) denom)⁻¹ • z) h1
          rw [hinc_d, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdF, map_one,
            one_mul, Finset.smul_sum] at h2
          rw [h2]
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs =>
            rw [Algebra.smul_def, map_mul (algebraMap (reesS K n) (FractionRing (reesS K n)))]
          conv_rhs => rw [Algebra.smul_def, map_mul]
          rw [← mul_assoc, fracReesS_algebraMap_eq n A (num j)]
        rw [hF_eq]
        exact Submodule.sum_mem W fun j _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨j, rfl⟩)
    intro y _
    obtain ⟨c₁, c₂, hc₂, rfl⟩ := IsFractionRing.div_surjective (reesS K n) y
    have hc₂0 : c₂ ≠ 0 := nonZeroDivisors.ne_zero hc₂
    obtain ⟨r₂, hr₂⟩ := reesS_sq_mem_range n A hsq c₂
    have hr₂0 : r₂ ≠ 0 := fun h => pow_ne_zero 2 hc₂0 (by rw [← hr₂, h, map_zero])
    have heq : algebraMap (reesS K n) (FractionRing (reesS K n)) c₁ /
          algebraMap (reesS K n) (FractionRing (reesS K n)) c₂ =
        (algebraMap (reesA K n A) (FractionRing (reesA K n A)) r₂)⁻¹ •
          algebraMap (reesS K n) (FractionRing (reesS K n)) (c₁ * c₂) := by
      have hc₂F : algebraMap (reesS K n) (FractionRing (reesS K n)) c₂ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (reesS K n) (FractionRing (reesS K n)))).mpr
          hc₂0
      have hr₂F : algebraMap (FractionRing (reesA K n A)) (FractionRing (reesS K n))
            (algebraMap (reesA K n A) (FractionRing (reesA K n A)) r₂) =
          (algebraMap (reesS K n) (FractionRing (reesS K n)) c₂) ^ 2 := by
        rw [fracReesS_algebraMap_eq, hr₂, map_pow]
      rw [Algebra.smul_def, map_inv₀, hr₂F, map_mul]
      field_simp [hc₂F]
    rw [heq]
    exact Submodule.smul_mem W _ (hC_mem (c₁ * c₂))
  let bRC : Module.Basis (Fin m) (FractionRing (reesA K n A)) (FractionRing (reesS K n)) :=
    Module.Basis.mk he_li he_span
  simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis bRC

/-- Helper: if `C_P = reesSAtT K n A` has a `V`-basis of size `d` over `V = (R_A)_{(t_A)}`,
then `d = Module.finrank (FractionRing R_A) (FractionRing C)`. -/
theorem basis_card_eq_frac_finrank [CharP K 2] [IsDomain S]
    (n : Ideal S) (A : Subalgebra K S) (hsq : ∀ s : S, s ^ 2 ∈ A)
    [IsDomain (Symbol.Gr (subFilt n A))] (d : ℕ)
    (bCP : letI : (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).IsPrime :=
        span_t_isPrime n A
      letI := reesSAtTAlgebraOverAAtT (K := K) n A
      Module.Basis (Fin d)
        (Localization.AtPrime (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))))
        (reesSAtT K n A)) :
    letI : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
    letI : IsDomain (reesS K n) := reesS_isDomain (K := K) n
    letI := fracReesSAlgebraOverFracReesA (K := K) n A
    d = Module.finrank (FractionRing (reesA K n A)) (FractionRing (reesS K n)) := by
  classical
  let tA := Family.t K (subFilt n A)
  let P : Ideal (reesA K n A) := Ideal.span ({tA} : Set (reesA K n A))
  let _ : P.IsPrime := span_t_isPrime n A
  let _ : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
  let _ : IsDomain (reesS K n) := reesS_isDomain (K := K) n
  let _ := reesSAtTAlgebraOverAAtT (K := K) n A
  let _ := fracReesSAlgebraOverFracReesA (K := K) n A
  let V := Localization.AtPrime P
  let C_P := reesSAtT K n A
  have hleP : P.primeCompl ≤ nonZeroDivisors (reesA K n A) := fun _ hs =>
    mem_nonZeroDivisors_of_ne_zero (fun h0 => hs (h0.symm ▸ P.zero_mem))
  have hleMC : P.primeCompl.map (reesIncl n A).toMonoidHom ≤ nonZeroDivisors (reesS K n) := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
      hs ((reesIncl_injective n A (h0.trans (map_zero _).symm)).symm ▸ P.zero_mem)
  have hV_surj : ∀ v : V, ∃ (r : reesA K n A) (s : P.primeCompl),
      v = IsLocalization.mk' (M := P.primeCompl) V r s := fun v => by
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.mk'_surjective (S := V) P.primeCompl v
    exact ⟨r, s, h.symm⟩
  have hC_surj : ∀ x : C_P, ∃ (c : reesS K n) (s : P.primeCompl.map (reesIncl n A).toMonoidHom),
      x = IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c s := fun x => by
    obtain ⟨⟨c, s⟩, h⟩ :=
      IsLocalization.mk'_surjective (S := C_P) (P.primeCompl.map (reesIncl n A).toMonoidHom) x
    exact ⟨c, s, h.symm⟩
  let ιV : V →+* FractionRing (reesA K n A) :=
    IsLocalization.lift (M := P.primeCompl)
      (g := algebraMap (reesA K n A) (FractionRing (reesA K n A)))
      (fun s => IsLocalization.map_units (FractionRing (reesA K n A)) ⟨s.val, hleP s.property⟩)
  let ιC : C_P →+* FractionRing (reesS K n) :=
    IsLocalization.lift (M := P.primeCompl.map (reesIncl n A).toMonoidHom)
      (g := algebraMap (reesS K n) (FractionRing (reesS K n)))
      (fun s => IsLocalization.map_units (FractionRing (reesS K n)) ⟨s.val, hleMC s.property⟩)
  have hιV_mk' : ∀ (r : reesA K n A) (s : P.primeCompl),
      algebraMap (reesA K n A) (FractionRing (reesA K n A)) r =
        algebraMap (reesA K n A) (FractionRing (reesA K n A)) s.val *
          ιV (IsLocalization.mk' (M := P.primeCompl) V r s) := fun r s =>
    (IsLocalization.lift_mk'_spec (M := P.primeCompl) (S := V)
      (g := algebraMap (reesA K n A) (FractionRing (reesA K n A)))
      _ r (ιV (IsLocalization.mk' (M := P.primeCompl) V r s)) s).mp rfl
  have hιC_mk' : ∀ (c : reesS K n) (s : P.primeCompl.map (reesIncl n A).toMonoidHom),
      algebraMap (reesS K n) (FractionRing (reesS K n)) c =
        algebraMap (reesS K n) (FractionRing (reesS K n)) s.val *
          ιC (IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c s) :=
    fun c s =>
      (IsLocalization.lift_mk'_spec (M := P.primeCompl.map (reesIncl n A).toMonoidHom) (S := C_P)
        (g := algebraMap (reesS K n) (FractionRing (reesS K n)))
        _ c (ιC (IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c s)) s).mp rfl
  have hιC_inj : Function.Injective ιC := by
    intro x₁ x₂ hx
    obtain ⟨c₁, s₁, rfl⟩ := hC_surj x₁
    obtain ⟨c₂, s₂, rfl⟩ := hC_surj x₂
    have h1 := hιC_mk' c₁ s₁
    have h2 := hιC_mk' c₂ s₂
    have heq : algebraMap (reesS K n) (FractionRing (reesS K n)) (s₂.val * c₁) =
        algebraMap (reesS K n) (FractionRing (reesS K n)) (s₁.val * c₂) := by
      rw [map_mul, map_mul, h1, h2, hx]; ring
    have heq' : s₂.val * c₁ = s₁.val * c₂ :=
      IsFractionRing.injective (reesS K n) (FractionRing (reesS K n)) heq
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap (reesS K n) C_P) heq'
  have hι_compat : ∀ (v : V) (x : C_P), ιC (v • x) = ιV v • ιC x := by
    intro v x
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1
    obtain ⟨r, s, rfl⟩ := hV_surj v
    rw [reesSAtT_algebraMap_mk' n A r s]
    have hs_nz : algebraMap (reesS K n) (FractionRing (reesS K n)) (reesIncl n A s.val) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (reesS K n) (FractionRing (reesS K n)))).mpr
        (nonZeroDivisors.ne_zero (hleMC ⟨s.val, s.property, rfl⟩))
    apply mul_left_cancel₀ hs_nz
    have hL := hιC_mk' (reesIncl n A r) ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩
    have hR := hιV_mk' r s
    rw [← hL, ← fracReesS_algebraMap_eq n A s.val, ← fracReesS_algebraMap_eq n A r, ← map_mul, hR]
  have hliF : LinearIndependent (FractionRing (reesA K n A)) (fun i : Fin d => ιC (bCP i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hfrac : ∀ i : Fin d, ∃ (r a : reesA K n A), a ≠ 0 ∧
        f i = algebraMap (reesA K n A) (FractionRing (reesA K n A)) r /
          algebraMap (reesA K n A) (FractionRing (reesA K n A)) a := fun i => by
      obtain ⟨r, a, ha, heq⟩ := IsFractionRing.div_surjective (reesA K n A) (f i)
      exact ⟨r, a, nonZeroDivisors.ne_zero ha, heq.symm⟩
    choose r a ha0 hra using hfrac
    let D : reesA K n A := ∏ i : Fin d, a i
    let coeffR : Fin d → reesA K n A := fun i => r i * ∏ j ∈ Finset.univ.erase i, a j
    have hsumCP : ∑ i : Fin d, (algebraMap (reesA K n A) V (coeffR i)) • bCP i = 0 := by
      apply hιC_inj
      rw [map_zero, map_sum]
      have h0 := congrArg (fun z : FractionRing (reesS K n) =>
        algebraMap (reesA K n A) (FractionRing (reesA K n A)) D • z) hf
      rw [smul_zero, Finset.smul_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hι_compat, smul_smul]
      congr 1
      have hιV_alg : ιV (algebraMap (reesA K n A) V (coeffR i)) =
          algebraMap (reesA K n A) (FractionRing (reesA K n A)) (coeffR i) :=
        IsLocalization.lift_eq _ (coeffR i)
      rw [hιV_alg]
      have hai : algebraMap (reesA K n A) (FractionRing (reesA K n A)) (a i) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (ha0 i)
      have hDsplit : algebraMap (reesA K n A) (FractionRing (reesA K n A)) D =
          algebraMap (reesA K n A) (FractionRing (reesA K n A)) (a i) *
            algebraMap (reesA K n A) (FractionRing (reesA K n A)) (∏ j ∈ Finset.univ.erase i, a j) := by
        rw [← map_mul, Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)]
      rw [hra i, hDsplit, map_mul]
      field_simp [hai]
    have hV0 : ∀ i : Fin d, algebraMap (reesA K n A) V (coeffR i) = 0 :=
      (Fintype.linearIndependent_iff (R := V) (v := bCP)).mp bCP.linearIndependent
        (fun i => algebraMap (reesA K n A) V (coeffR i)) (by exact hsumCP)
    intro i
    have hci0 : coeffR i = 0 :=
      IsLocalization.injective V hleP ((hV0 i).trans (map_zero _).symm)
    have hprod0 : ∏ j ∈ Finset.univ.erase i, a j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => ha0 j
    have hri0 : r i = 0 := (mul_eq_zero.mp hci0).resolve_right hprod0
    rw [hra i, hri0, map_zero, zero_div]
  have hspanF : ⊤ ≤ Submodule.span (FractionRing (reesA K n A))
      (Set.range (fun i : Fin d => ιC (bCP i))) := by
    intro y _
    obtain ⟨c₁, c₂, hc₂, rfl⟩ := IsFractionRing.div_surjective (reesS K n) y
    have hc₂0 : c₂ ≠ 0 := nonZeroDivisors.ne_zero hc₂
    obtain ⟨r₂, hr₂⟩ := reesS_sq_mem_range n A hsq c₂
    have hprod_eq : algebraMap (reesS K n) (FractionRing (reesS K n)) c₁ /
          algebraMap (reesS K n) (FractionRing (reesS K n)) c₂ =
        (algebraMap (reesA K n A) (FractionRing (reesA K n A)) r₂)⁻¹ •
          ιC (algebraMap (reesS K n) C_P (c₁ * c₂)) := by
      have hc₂F : algebraMap (reesS K n) (FractionRing (reesS K n)) c₂ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc₂0
      have hr₂F : algebraMap (FractionRing (reesA K n A)) (FractionRing (reesS K n))
            (algebraMap (reesA K n A) (FractionRing (reesA K n A)) r₂) =
          (algebraMap (reesS K n) (FractionRing (reesS K n)) c₂) ^ 2 := by
        rw [fracReesS_algebraMap_eq, hr₂, map_pow]
      have hιC_alg : ιC (algebraMap (reesS K n) C_P (c₁ * c₂)) =
          algebraMap (reesS K n) (FractionRing (reesS K n)) (c₁ * c₂) :=
        IsLocalization.lift_eq _ (c₁ * c₂)
      rw [hιC_alg, Algebra.smul_def, map_inv₀, hr₂F, map_mul]
      field_simp [hc₂F]
    rw [hprod_eq]
    refine Submodule.smul_mem _ _ ?_
    have hrep := (bCP.sum_repr (algebraMap (reesS K n) C_P (c₁ * c₂))).symm
    have hmap := congrArg ιC hrep
    rw [map_sum] at hmap
    rw [hmap]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hι_compat]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bFC := Module.Basis.mk hliF hspanF
  exact (by simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis bFC).symm)

/-- **Main Theorem `cor:normalcone` (Generic reducedness of the tangent cone):**
Let `S` be a finitely generated characteristic-two `K`-domain, `n ≠ ⊤` an ideal, `A ⊆ S` a
subalgebra containing `S^2`, and suppose `gr_F A` is a domain. Then:
1. `C_P` (the localization of the ordinary extended Rees ring `C` at `(t_A)`) is a free module
   over the DVR `V = (R_A)_{(t_A)}` of rank `d = [Frac S : Frac A]`.
2. The generic fiber `T_gen` of `C / (t) ≃ gr_n S` over `Frac(gr_F A)` has
   `Module.finrank (Frac(gr_F A)) T_gen = [Frac S : Frac A]`.
3. Under the rank-equality hypothesis
   `Module.finrank (Frac(gr_F A)) (T_gen ⧸ nilradical T_gen) = [Frac S : Frac A]`,
   `T_gen` is **reduced** (`IsReduced T_gen`), i.e., `gr_n S` is generically reduced! -/
theorem cor_normalcone_generically_reduced [CharP K 2] [IsDomain S] [Algebra.FiniteType K S]
    (n : Ideal S) (hn : n ≠ ⊤) (A : Subalgebra K S)
    (hsq : ∀ s : S, s ^ 2 ∈ A) [IsDomain (Symbol.Gr (subFilt n A))] :
    letI : (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).IsPrime :=
      span_t_isPrime n A
    letI := reesSAtTAlgebraOverAAtT (K := K) n A
    letI := fracSAlgebraOverFracA A
    letI := tangentConeGenericAlgebra (K := K) n A
    Module.Free (Localization.AtPrime (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))))
      (reesSAtT K n A) ∧
    Module.Finite (FractionRing (Symbol.Gr (subFilt n A))) (tangentConeGeneric K n A) ∧
    Module.finrank (FractionRing (Symbol.Gr (subFilt n A))) (tangentConeGeneric K n A) =
      Module.finrank (FractionRing A) (FractionRing S) ∧
    (Module.finrank (FractionRing (Symbol.Gr (subFilt n A)))
        (tangentConeGeneric K n A ⧸ nilradical (tangentConeGeneric K n A)) =
      Module.finrank (FractionRing A) (FractionRing S) →
      IsReduced (tangentConeGeneric K n A)) := by
  classical
  let tA := Family.t K (subFilt n A)
  let P : Ideal (reesA K n A) := Ideal.span ({tA} : Set (reesA K n A))
  let _ : P.IsPrime := span_t_isPrime n A
  let _ : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
  let _ : IsDomain (reesS K n) := reesS_isDomain (K := K) n
  let _ := reesSAlgebraOverA n A
  let _ := reesSAtTAlgebraOverAAtT (K := K) n A
  let _ := fracSAlgebraOverFracA A
  let _ := fracReesSAlgebraOverFracReesA (K := K) n A
  let _ := tangentConeGenericAlgebra (K := K) n A
  let V := Localization.AtPrime P
  let C_P := reesSAtT K n A
  let Fgr := FractionRing (Symbol.Gr (subFilt n A))
  let Tgen := tangentConeGeneric K n A
  have hleP : P.primeCompl ≤ nonZeroDivisors (reesA K n A) := fun _ hs =>
    mem_nonZeroDivisors_of_ne_zero (fun h0 => hs (h0.symm ▸ P.zero_mem))
  have hleMC : P.primeCompl.map (reesIncl n A).toMonoidHom ≤ nonZeroDivisors (reesS K n) := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
      hs ((reesIncl_injective n A (h0.trans (map_zero _).symm)).symm ▸ P.zero_mem)
  let _ : IsDomain V := IsLocalization.isDomain_of_le_nonZeroDivisors (M := P.primeCompl) V hleP
  let _ : IsDomain C_P :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P hleMC
  have hV_surj : ∀ v : V, ∃ (r : reesA K n A) (s : P.primeCompl),
      v = IsLocalization.mk' (M := P.primeCompl) V r s := fun v => by
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.mk'_surjective (S := V) P.primeCompl v
    exact ⟨r, s, h.symm⟩
  have hC_surj : ∀ x : C_P, ∃ (c : reesS K n) (s : P.primeCompl),
      x = IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c
        ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩ := fun x => by
    obtain ⟨⟨c, ⟨_, ⟨s, hs, rfl⟩⟩⟩, h⟩ :=
      IsLocalization.mk'_surjective (S := C_P) (P.primeCompl.map (reesIncl n A).toMonoidHom) x
    exact ⟨c, ⟨s, hs⟩, h.symm⟩
  have hT_surj : ∀ y : Tgen, ∃ (u : Symbol.Gr (Symbol.adic n)) (v : nonZeroDivisors (Symbol.Gr (subFilt n A))),
      y = IsLocalization.mk' (M := (nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom)
        Tgen u ⟨grIncl n A v.val, ⟨v.val, v.property, rfl⟩⟩ := fun y => by
    obtain ⟨⟨u, ⟨_, ⟨v, hv, rfl⟩⟩⟩, h⟩ :=
      IsLocalization.mk'_surjective (S := Tgen)
        ((nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom) y
    exact ⟨u, ⟨v, hv⟩, h.symm⟩
  let π : V := algebraMap (reesA K n A) V tA
  have hmV : IsLocalRing.maximalIdeal V = Ideal.span ({π} : Set V) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P), Ideal.map_span, Set.image_singleton]
  have hsepV : ∀ v : V, (∀ k : ℕ, π ^ k ∣ v) → v = 0 := localization_at_t_separated n hn A
  have hVC_inj : Function.Injective (algebraMap V C_P) := by
    intro v₁ v₂ hv
    obtain ⟨r₁, s₁, rfl⟩ := hV_surj v₁
    obtain ⟨r₂, s₂, rfl⟩ := hV_surj v₂
    rw [reesSAtT_algebraMap_mk' n A r₁ s₁, reesSAtT_algebraMap_mk' n A r₂ s₂,
      IsLocalization.mk'_eq_iff_eq] at hv
    obtain ⟨⟨_, ⟨u, hu, rfl⟩⟩, heq⟩ :=
      (IsLocalization.eq_iff_exists (P.primeCompl.map (reesIncl n A).toMonoidHom) C_P).mp hv
    have heq' : u * (s₂.val * r₁) = u * (s₁.val * r₂) := by
      apply reesIncl_injective n A
      rw [map_mul, map_mul, map_mul, map_mul]
      exact heq
    have hu0 : u ≠ 0 := fun h0 => hu (h0.symm ▸ P.zero_mem)
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap (reesA K n A) V) (mul_left_cancel₀ hu0 heq')
  have hCP_fin : Module.Finite V C_P := by
    have hC_fin : Module.Finite (reesA K n A) (reesS K n) := reesS_finite n A hsq
    obtain ⟨u, hu⟩ := hC_fin.fg_top
    have hspan_c : ∀ z : reesS K n, z ∈ Submodule.span (reesA K n A) (u : Set (reesS K n)) →
        algebraMap (reesS K n) C_P z ∈
          Submodule.span V ((u.image (algebraMap (reesS K n) C_P) : Finset C_P) : Set C_P) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem g hg => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add g₁ g₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | smul r g _ hg =>
        have hsm : algebraMap (reesS K n) C_P (r • g) =
            (algebraMap (reesA K n A) V r) • algebraMap (reesS K n) C_P g := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1
          exact (reesSAtT_algebraMap_eq n A r).symm
        rw [hsm]; exact Submodule.smul_mem _ _ hg
    refine ⟨⟨u.image (algebraMap (reesS K n) C_P), eq_top_iff.mpr fun x _ => ?_⟩⟩
    obtain ⟨c, s, rfl⟩ := hC_surj x
    have hcmem : c ∈ Submodule.span (reesA K n A) (u : Set (reesS K n)) := by rw [hu]; trivial
    have hmk : IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c
          ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩ =
        (IsLocalization.mk' (M := P.primeCompl) V 1 s) • algebraMap (reesS K n) C_P c := by
      rw [Algebra.smul_def, reesSAtT_algebraMap_mk' n A 1 s, map_one,
        ← IsLocalization.mk'_one (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c,
        ← IsLocalization.mk'_mul, one_mul]
      congr 1
      apply Subtype.ext; exact (mul_one _).symm
    rw [hmk]
    exact Submodule.smul_mem _ _ (hspan_c c hcmem)
  have hCP_tf : ∀ (v : V) (x : C_P), v • x = 0 → v = 0 ∨ x = 0 := fun v x hvx => by
    rw [Algebra.smul_def, mul_eq_zero] at hvx
    exact hvx.imp (fun h => hVC_inj (h.trans (map_zero _).symm)) id
  -- Canonical surjective `toFgr : V →+* Fgr` with kernel `IsLocalRing.maximalIdeal V`
  let toFgr : V →+* Fgr :=
    IsLocalization.lift (M := P.primeCompl)
      (g := (algebraMap (Symbol.Gr (subFilt n A)) Fgr).comp (Family.special K (subFilt n A)).toRingHom)
      (fun s => by
        have hsp : Family.special K (subFilt n A) s.val ≠ 0 := fun h0 =>
          s.property (Ideal.mem_span_singleton.mpr ((Family.special_zero K (subFilt n A) s.val).mp h0))
        exact IsLocalization.map_units Fgr ⟨_, mem_nonZeroDivisors_of_ne_zero hsp⟩)
  have htoFgr_mk' : ∀ (r : reesA K n A) (s : P.primeCompl),
      algebraMap (Symbol.Gr (subFilt n A)) Fgr (Family.special K (subFilt n A) r) =
        algebraMap (Symbol.Gr (subFilt n A)) Fgr (Family.special K (subFilt n A) s.val) *
          toFgr (IsLocalization.mk' (M := P.primeCompl) V r s) := fun r s =>
    (IsLocalization.lift_mk'_spec (M := P.primeCompl) (S := V)
      (g := (algebraMap (Symbol.Gr (subFilt n A)) Fgr).comp (Family.special K (subFilt n A)).toRingHom)
      _ r (toFgr (IsLocalization.mk' (M := P.primeCompl) V r s)) s).mp rfl
  have htoFgr_surj : Function.Surjective toFgr := by
    intro y
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (Symbol.Gr (subFilt n A)) y
    obtain ⟨r, rfl⟩ := Family.special_surjective K (subFilt n A) u
    obtain ⟨s, rfl⟩ := Family.special_surjective K (subFilt n A) v
    have hsP : s ∈ P.primeCompl := fun h =>
      nonZeroDivisors.ne_zero hv ((Family.special_zero K (subFilt n A) s).mpr (Ideal.mem_span_singleton.mp h))
    refine ⟨IsLocalization.mk' (M := P.primeCompl) V r ⟨s, hsP⟩, ?_⟩
    have hsp := htoFgr_mk' r ⟨s, hsP⟩
    have hvF : algebraMap (Symbol.Gr (subFilt n A)) Fgr (Family.special K (subFilt n A) s) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hv)
    exact (eq_div_iff hvF).mpr (by rw [mul_comm]; exact hsp.symm)
  have htoFgr_ker : RingHom.ker toFgr = IsLocalRing.maximalIdeal V := by
    ext v
    rw [RingHom.mem_ker]
    obtain ⟨r, s, rfl⟩ := hV_surj v
    have hsp := htoFgr_mk' r s
    constructor
    · intro h0
      rw [h0, mul_zero] at hsp
      have hr0 : Family.special K (subFilt n A) r = 0 :=
        IsFractionRing.injective _ _ (hsp.trans (map_zero _).symm)
      obtain ⟨q, rfl⟩ := (Family.special_zero K (subFilt n A) r).mp hr0
      rw [hmV, Ideal.mem_span_singleton]
      refine ⟨IsLocalization.mk' (M := P.primeCompl) V q s, ?_⟩
      change IsLocalization.mk' (M := P.primeCompl) V (tA * q) s =
        algebraMap (reesA K n A) V tA * IsLocalization.mk' (M := P.primeCompl) V q s
      rw [← IsLocalization.mk'_one (M := P.primeCompl) V tA, ← IsLocalization.mk'_mul]
      congr 1; apply Subtype.ext; exact (one_mul _).symm
    · intro hm
      rw [hmV, Ideal.mem_span_singleton] at hm
      rcases hm with ⟨w, hw⟩
      have hπ0 : toFgr π = 0 := by
        change toFgr (algebraMap (reesA K n A) V tA) = 0
        rw [IsLocalization.lift_eq]
        change algebraMap (Symbol.Gr (subFilt n A)) Fgr (Family.special K (subFilt n A) tA) = 0
        rw [(Family.special_zero K (subFilt n A) tA).mpr dvd_rfl, map_zero]
      rw [hw, map_mul, hπ0, zero_mul]
  -- Canonical surjective `specGen : C_P →+* Tgen` with kernel `π • C_P`
  let specGen : C_P →+* Tgen :=
    IsLocalization.lift (M := P.primeCompl.map (reesIncl n A).toMonoidHom)
      (g := (algebraMap (Symbol.Gr (Symbol.adic n)) Tgen).comp (Family.special K (Symbol.adic n)).toRingHom)
      (fun ⟨_, ⟨s, hs, rfl⟩⟩ => by
        change IsUnit (algebraMap (Symbol.Gr (Symbol.adic n)) Tgen
          (Family.special K (Symbol.adic n) (reesIncl n A s)))
        rw [← grIncl_special]
        have hsp : Family.special K (subFilt n A) s ≠ 0 := fun h0 =>
          hs (Ideal.mem_span_singleton.mpr ((Family.special_zero K (subFilt n A) s).mp h0))
        exact IsLocalization.map_units
          (M := (nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom) Tgen
          ⟨grIncl n A (Family.special K (subFilt n A) s),
            ⟨_, mem_nonZeroDivisors_of_ne_zero hsp, rfl⟩⟩)
  have hspec_mk' : ∀ (c : reesS K n) (s : P.primeCompl),
      algebraMap (Symbol.Gr (Symbol.adic n)) Tgen (Family.special K (Symbol.adic n) c) =
        algebraMap (Symbol.Gr (Symbol.adic n)) Tgen (Family.special K (Symbol.adic n) (reesIncl n A s.val)) *
          specGen (IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c
            ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩) := fun c s =>
    (IsLocalization.lift_mk'_spec (M := P.primeCompl.map (reesIncl n A).toMonoidHom) (S := C_P)
      (g := (algebraMap (Symbol.Gr (Symbol.adic n)) Tgen).comp (Family.special K (Symbol.adic n)).toRingHom)
      _ c
      (specGen (IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c
        ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩))
      ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩).mp rfl
  have hspec_smul : ∀ (v : V) (x : C_P), specGen (v • x) = toFgr v • specGen x := by
    intro v x
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1
    obtain ⟨r, s, rfl⟩ := hV_surj v
    rw [reesSAtT_algebraMap_mk' n A r s]
    have hs_sp : Family.special K (subFilt n A) s.val ≠ 0 := fun h0 =>
      s.property (Ideal.mem_span_singleton.mpr ((Family.special_zero K (subFilt n A) s.val).mp h0))
    have hu : IsUnit (algebraMap (Symbol.Gr (Symbol.adic n)) Tgen
        (grIncl n A (Family.special K (subFilt n A) s.val))) :=
      IsLocalization.map_units
        (M := (nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom) Tgen
        ⟨_, ⟨_, mem_nonZeroDivisors_of_ne_zero hs_sp, rfl⟩⟩
    obtain ⟨U, hU⟩ := hu
    have hL := hspec_mk' (reesIncl n A r) s
    have hR := htoFgr_mk' r s
    have heq : (U : Tgen) * specGen (IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom)
          C_P (reesIncl n A r) ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩) =
        (U : Tgen) * algebraMap Fgr Tgen (toFgr (IsLocalization.mk' (M := P.primeCompl) V r s)) := by
      have hL' : (U : Tgen) * specGen (IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom)
            C_P (reesIncl n A r) ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩) =
          algebraMap (Symbol.Gr (Symbol.adic n)) Tgen
            (grIncl n A (Family.special K (subFilt n A) r)) := by
        rw [hU, grIncl_special, grIncl_special]; exact hL.symm
      rw [hL', hU, ← tangentConeGeneric_algebraMap_eq n A, ← tangentConeGeneric_algebraMap_eq n A,
        ← map_mul, hR]
    have hfin := congrArg ((U⁻¹ : Tgenˣ).val * ·) heq
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hfin
  have hspec_surj : Function.Surjective specGen := by
    intro y
    obtain ⟨u, ⟨v, hv⟩, rfl⟩ := hT_surj y
    obtain ⟨c, rfl⟩ := Family.special_surjective K (Symbol.adic n) u
    obtain ⟨s, rfl⟩ := Family.special_surjective K (subFilt n A) v
    have hsP : s ∈ P.primeCompl := fun h =>
      nonZeroDivisors.ne_zero hv
        ((Family.special_zero K (subFilt n A) s).mpr (Ideal.mem_span_singleton.mp h))
    refine ⟨IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c
      ⟨reesIncl n A s, ⟨s, hsP, rfl⟩⟩, ?_⟩
    have hL := hspec_mk' c ⟨s, hsP⟩
    have hu : IsUnit (algebraMap (Symbol.Gr (Symbol.adic n)) Tgen
        (grIncl n A (Family.special K (subFilt n A) s))) :=
      IsLocalization.map_units
        (M := (nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom) Tgen
        ⟨_, ⟨_, hv, rfl⟩⟩
    obtain ⟨U, hU⟩ := hu
    have heq : (U : Tgen) * specGen (IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom)
          C_P c ⟨reesIncl n A s, ⟨s, hsP, rfl⟩⟩) =
        (U : Tgen) * IsLocalization.mk'
          (M := (nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom)
          Tgen (Family.special K (Symbol.adic n) c)
          ⟨grIncl n A (Family.special K (subFilt n A) s), ⟨_, hv, rfl⟩⟩ := by
      have hR : (U : Tgen) * IsLocalization.mk'
            (M := (nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom)
            Tgen (Family.special K (Symbol.adic n) c)
            ⟨grIncl n A (Family.special K (subFilt n A) s), ⟨_, hv, rfl⟩⟩ =
          algebraMap (Symbol.Gr (Symbol.adic n)) Tgen (Family.special K (Symbol.adic n) c) := by
        rw [hU]
        exact IsLocalization.mk'_spec'
          (M := (nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom)
          Tgen (Family.special K (Symbol.adic n) c)
          ⟨grIncl n A (Family.special K (subFilt n A) s), ⟨_, hv, rfl⟩⟩
      rw [hR, hU, grIncl_special]
      exact hL.symm
    have hfin := congrArg ((U⁻¹ : Tgenˣ).val * ·) heq
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hfin
  have hspec_ker : ∀ x : C_P, specGen x = 0 ↔ ∃ y : C_P, x = π • y := by
    intro x
    constructor
    · intro hx0
      obtain ⟨c, s, rfl⟩ := hC_surj x
      have hL := hspec_mk' c s
      rw [hx0, mul_zero] at hL
      have h0 : algebraMap (Symbol.Gr (Symbol.adic n)) Tgen (Family.special K (Symbol.adic n) c) =
          algebraMap (Symbol.Gr (Symbol.adic n)) Tgen 0 := by rw [map_zero]; exact hL
      obtain ⟨⟨_, ⟨u, hu, rfl⟩⟩, heq⟩ :=
        (IsLocalization.eq_iff_exists
          ((nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom) Tgen).mp h0
      rw [mul_zero] at heq
      obtain ⟨r, rfl⟩ := Family.special_surjective K (subFilt n A) u
      have hrP : r ∈ P.primeCompl := fun h =>
        nonZeroDivisors.ne_zero hu
          ((Family.special_zero K (subFilt n A) r).mpr (Ideal.mem_span_singleton.mp h))
      have hsp0 : Family.special K (Symbol.adic n) (reesIncl n A r * c) = 0 := by
        rw [map_mul, ← grIncl_special]; exact heq
      obtain ⟨c', hc'⟩ := (Family.special_zero K (Symbol.adic n) _).mp hsp0
      refine ⟨IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c'
        ⟨reesIncl n A (r * s.val), ⟨r * s.val, P.primeCompl.mul_mem hrP s.property, rfl⟩⟩, ?_⟩
      rw [Algebra.smul_def, reesSAtT_algebraMap_eq n A tA, reesIncl_t n A,
        ← IsLocalization.mk'_one (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P _,
        ← IsLocalization.mk'_mul, one_mul, IsLocalization.mk'_eq_iff_eq]
      change algebraMap (reesS K n) C_P (reesIncl n A (r * s.val) * c) =
        algebraMap (reesS K n) C_P (reesIncl n A s.val * (Family.t K (Symbol.adic n) * c'))
      congr 1
      rw [map_mul, ← hc']; ring
    · rintro ⟨y, rfl⟩
      rw [hspec_smul]
      have hπ0 : toFgr π = 0 := by
        rw [← RingHom.mem_ker, htoFgr_ker, hmV]; exact Ideal.subset_span rfl
      rw [hπ0, zero_smul]
  -- Apply our abstract DVR specialization lemma to get matching `Fin d` bases of `C_P` and `Tgen`!
  obtain ⟨d, ⟨bCP⟩, ⟨bTgen⟩⟩ :=
    dvr_special_fiber_bases (V := V) (C_P := C_P) (Fgr := Fgr) (Tgen := Tgen)
      hCP_tf π hmV hsepV toFgr htoFgr_surj htoFgr_ker
      specGen hspec_surj hspec_smul hspec_ker
  have hCP_free : Module.Free V C_P := Module.Free.of_basis bCP
  have hd_eq_fracC : d = Module.finrank (FractionRing (reesA K n A)) (FractionRing (reesS K n)) :=
    basis_card_eq_frac_finrank n A hsq d bCP
  have hTgen_fin : Module.Finite Fgr Tgen := Module.Finite.of_basis bTgen
  have hTgen_rank : Module.finrank Fgr Tgen = Module.finrank (FractionRing A) (FractionRing S) := by
    calc
      Module.finrank Fgr Tgen = d := by simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis bTgen
      _ = Module.finrank (FractionRing (reesA K n A)) (FractionRing (reesS K n)) := hd_eq_fracC
      _ = Module.finrank (FractionRing A) (FractionRing S) := fracRees_finrank_eq_fracS_finrank n A hsq
  refine ⟨hCP_free, hTgen_fin, hTgen_rank, fun hrank_red => ?_⟩
  let qNil : Tgen →ₗ[Fgr] (Tgen ⧸ nilradical Tgen) :=
    (Ideal.Quotient.mkₐ Fgr (nilradical Tgen)).toLinearMap
  have hqSurj : Function.Surjective qNil := Ideal.Quotient.mkₐ_surjective Fgr _
  have hrange : LinearMap.range qNil = ⊤ := LinearMap.range_eq_top.mpr hqSurj
  have hker : LinearMap.ker qNil = (nilradical Tgen).restrictScalars Fgr := by
    ext z
    exact Ideal.Quotient.eq_zero_iff_mem
  have hadd := LinearMap.finrank_range_add_finrank_ker qNil
  have hrange_eq : Module.finrank Fgr (LinearMap.range qNil) =
      Module.finrank Fgr (Tgen ⧸ nilradical Tgen) := by
    rw [hrange]; exact finrank_top Fgr (Tgen ⧸ nilradical Tgen)
  rw [hrange_eq, hTgen_rank, hrank_red] at hadd
  have hker0 : Module.finrank Fgr (LinearMap.ker qNil) = 0 := by omega
  have hker_bot : LinearMap.ker qNil = ⊥ :=
    (Submodule.finrank_eq_zero (S := LinearMap.ker qNil)).mp hker0
  refine ⟨fun x hx => ?_⟩
  have hmem : x ∈ LinearMap.ker qNil := by rw [hker]; exact hx
  rwa [hker_bot, Submodule.mem_bot] at hmem

/-- **Normalization step of `cor:normalcone` (`baseline/cohomology.tex` L2581–2583):**
When the generic fiber `T_gen` is reduced, `C_P` is a **discrete valuation ring** with maximal
ideal generated by `t` — in particular `C_P` is **normal** (`IsIntegrallyClosed C_P`), so
normalization of `C` is already an isomorphism at the generic point of `t = 0`! -/
theorem cor_normalcone_dvr_at_generic_special_fiber [CharP K 2] [IsDomain S] [Algebra.FiniteType K S]
    (n : Ideal S) (hn : n ≠ ⊤) (A : Subalgebra K S)
    (hsq : ∀ s : S, s ^ 2 ∈ A) [IsDomain (Symbol.Gr (subFilt n A))]
    (hred : IsReduced (tangentConeGeneric K n A)) :
    letI : (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).IsPrime :=
      span_t_isPrime n A
    letI : IsDomain (reesSAtT K n A) :=
      letI : IsDomain (reesS K n) := reesS_isDomain (K := K) n
      IsLocalization.isDomain_of_le_nonZeroDivisors
        (M := (Ideal.span ({Family.t K (subFilt n A)} : Set (reesA K n A))).primeCompl.map
          (reesIncl n A).toMonoidHom) _
        (by
          rintro _ ⟨s, hs, rfl⟩
          exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
            hs ((reesIncl_injective n A (h0.trans (map_zero _).symm)).symm ▸ Ideal.zero_mem _))
    IsDiscreteValuationRing (reesSAtT K n A) ∧ IsIntegrallyClosed (reesSAtT K n A) := by
  classical
  let tA := Family.t K (subFilt n A)
  let P : Ideal (reesA K n A) := Ideal.span ({tA} : Set (reesA K n A))
  let _ : P.IsPrime := span_t_isPrime n A
  let _ : IsDomain (reesA K n A) := reesA_isDomain (K := K) n A
  let _ : IsDomain (reesS K n) := reesS_isDomain (K := K) n
  let _ := reesSAtTAlgebraOverAAtT (K := K) n A
  let V := Localization.AtPrime P
  let C_P := reesSAtT K n A
  let Tgen := tangentConeGeneric K n A
  have hleP : P.primeCompl ≤ nonZeroDivisors (reesA K n A) := fun _ hs =>
    mem_nonZeroDivisors_of_ne_zero (fun h0 => hs (h0.symm ▸ P.zero_mem))
  have hleMC : P.primeCompl.map (reesIncl n A).toMonoidHom ≤ nonZeroDivisors (reesS K n) := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
      hs ((reesIncl_injective n A (h0.trans (map_zero _).symm)).symm ▸ P.zero_mem)
  let _ : IsDomain V := IsLocalization.isDomain_of_le_nonZeroDivisors (M := P.primeCompl) V hleP
  let _ : IsDomain C_P :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P hleMC
  have hV_surj : ∀ v : V, ∃ (r : reesA K n A) (s : P.primeCompl),
      v = IsLocalization.mk' (M := P.primeCompl) V r s := fun v => by
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.mk'_surjective (S := V) P.primeCompl v
    exact ⟨r, s, h.symm⟩
  have hC_surj : ∀ x : C_P, ∃ (c : reesS K n) (s : P.primeCompl),
      x = IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c
        ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩ := fun x => by
    obtain ⟨⟨c, ⟨_, ⟨s, hs, rfl⟩⟩⟩, h⟩ :=
      IsLocalization.mk'_surjective (S := C_P) (P.primeCompl.map (reesIncl n A).toMonoidHom) x
    exact ⟨c, ⟨s, hs⟩, h.symm⟩
  let π : V := algebraMap (reesA K n A) V tA
  let πC : C_P := algebraMap V C_P π
  have hmV : IsLocalRing.maximalIdeal V = Ideal.span ({π} : Set V) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P), Ideal.map_span, Set.image_singleton]
  have hsepV : ∀ v : V, (∀ k : ℕ, π ^ k ∣ v) → v = 0 := localization_at_t_separated n hn A
  -- `Tgen` is nontrivial because `grIncl` is injective and `gr_F A` is a domain
  have hTgen_nt : Nontrivial Tgen := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have h10' : algebraMap (Symbol.Gr (Symbol.adic n)) Tgen 1 =
        algebraMap (Symbol.Gr (Symbol.adic n)) Tgen 0 := by rw [map_one, map_zero]; exact h10
    obtain ⟨⟨_, ⟨u, hu, rfl⟩⟩, heq⟩ :=
      (IsLocalization.eq_iff_exists
        ((nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom) Tgen).mp h10'
    rw [mul_one, mul_zero] at heq
    exact nonZeroDivisors.ne_zero hu (grIncl_injective n A (heq.trans (map_zero _).symm))
  -- Every `x ∈ C_P` has `x ^ 2 ∈ Set.range (algebraMap V C_P)`
  have hsqCP : ∀ x : C_P, ∃ v : V, algebraMap V C_P v = x ^ 2 := by
    intro x
    obtain ⟨c, s, rfl⟩ := hC_surj x
    obtain ⟨r, hr⟩ := reesS_sq_mem_range n A hsq c
    have hs2 : s.val ^ 2 ∈ P.primeCompl := by rw [sq]; exact P.primeCompl.mul_mem s.property s.property
    refine ⟨IsLocalization.mk' (M := P.primeCompl) V r ⟨s.val ^ 2, hs2⟩, ?_⟩
    have hmul : (reesIncl n A s.val * reesIncl n A s.val) * reesIncl n A r =
        reesIncl n A (s.val ^ 2) * (c * c) := by
      rw [hr, sq, sq, map_mul]
    rw [reesSAtT_algebraMap_mk' n A r ⟨s.val ^ 2, hs2⟩]
    conv_rhs => rw [sq, ← IsLocalization.mk'_mul]
    exact (IsLocalization.mk'_eq_iff_eq
      (M := P.primeCompl.map (reesIncl n A).toMonoidHom) (S := C_P)).mpr
      (congrArg (algebraMap (reesS K n) C_P) hmul)
  let specGen : C_P →+* Tgen :=
    IsLocalization.lift (M := P.primeCompl.map (reesIncl n A).toMonoidHom)
      (g := (algebraMap (Symbol.Gr (Symbol.adic n)) Tgen).comp (Family.special K (Symbol.adic n)).toRingHom)
      (fun ⟨_, ⟨s, hs, rfl⟩⟩ => by
        change IsUnit (algebraMap (Symbol.Gr (Symbol.adic n)) Tgen
          (Family.special K (Symbol.adic n) (reesIncl n A s)))
        rw [← grIncl_special]
        have hsp : Family.special K (subFilt n A) s ≠ 0 := fun h0 =>
          hs (Ideal.mem_span_singleton.mpr ((Family.special_zero K (subFilt n A) s).mp h0))
        exact IsLocalization.map_units
          (M := (nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom) Tgen
          ⟨grIncl n A (Family.special K (subFilt n A) s),
            ⟨_, mem_nonZeroDivisors_of_ne_zero hsp, rfl⟩⟩)
  have hspec_mk' : ∀ (c : reesS K n) (s : P.primeCompl),
      algebraMap (Symbol.Gr (Symbol.adic n)) Tgen (Family.special K (Symbol.adic n) c) =
        algebraMap (Symbol.Gr (Symbol.adic n)) Tgen (Family.special K (Symbol.adic n) (reesIncl n A s.val)) *
          specGen (IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c
            ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩) := fun c s =>
    (IsLocalization.lift_mk'_spec (M := P.primeCompl.map (reesIncl n A).toMonoidHom) (S := C_P)
      (g := (algebraMap (Symbol.Gr (Symbol.adic n)) Tgen).comp (Family.special K (Symbol.adic n)).toRingHom)
      _ c
      (specGen (IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c
        ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩))
      ⟨reesIncl n A s.val, ⟨s.val, s.property, rfl⟩⟩).mp rfl
  have hspec_πC : specGen πC = 0 := by
    have hπC : πC = algebraMap (reesS K n) C_P (Family.t K (Symbol.adic n)) := by
      change algebraMap V C_P (algebraMap (reesA K n A) V tA) = _
      rw [reesSAtT_algebraMap_eq n A tA, reesIncl_t n A]
    rw [hπC, IsLocalization.lift_eq]
    change algebraMap (Symbol.Gr (Symbol.adic n)) Tgen
      (Family.special K (Symbol.adic n) (Family.t K (Symbol.adic n))) = 0
    rw [(Family.special_zero K (Symbol.adic n) _).mpr dvd_rfl, map_zero]
  have hspec_ker : ∀ x : C_P, specGen x = 0 ↔ x ∈ Ideal.span ({πC} : Set C_P) := by
    intro x
    constructor
    · intro hx0
      obtain ⟨c, s, rfl⟩ := hC_surj x
      have hL := hspec_mk' c s
      rw [hx0, mul_zero] at hL
      have h0 : algebraMap (Symbol.Gr (Symbol.adic n)) Tgen (Family.special K (Symbol.adic n) c) =
          algebraMap (Symbol.Gr (Symbol.adic n)) Tgen 0 := by rw [map_zero]; exact hL
      obtain ⟨⟨_, ⟨u, hu, rfl⟩⟩, heq⟩ :=
        (IsLocalization.eq_iff_exists
          ((nonZeroDivisors (Symbol.Gr (subFilt n A))).map (grIncl n A).toMonoidHom) Tgen).mp h0
      rw [mul_zero] at heq
      obtain ⟨r, rfl⟩ := Family.special_surjective K (subFilt n A) u
      have hrP : r ∈ P.primeCompl := fun h =>
        nonZeroDivisors.ne_zero hu
          ((Family.special_zero K (subFilt n A) r).mpr (Ideal.mem_span_singleton.mp h))
      have hsp0 : Family.special K (Symbol.adic n) (reesIncl n A r * c) = 0 := by
        rw [map_mul, ← grIncl_special]; exact heq
      obtain ⟨c', hc'⟩ := (Family.special_zero K (Symbol.adic n) _).mp hsp0
      rw [Ideal.mem_span_singleton]
      refine ⟨IsLocalization.mk' (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P c'
        ⟨reesIncl n A (r * s.val), ⟨r * s.val, P.primeCompl.mul_mem hrP s.property, rfl⟩⟩, ?_⟩
      have hπC : πC = algebraMap (reesS K n) C_P (Family.t K (Symbol.adic n)) := by
        change algebraMap V C_P (algebraMap (reesA K n A) V tA) = _
        rw [reesSAtT_algebraMap_eq n A tA, reesIncl_t n A]
      rw [hπC, ← IsLocalization.mk'_one (M := P.primeCompl.map (reesIncl n A).toMonoidHom) C_P _,
        ← IsLocalization.mk'_mul, one_mul, IsLocalization.mk'_eq_iff_eq]
      change algebraMap (reesS K n) C_P (reesIncl n A (r * s.val) * c) =
        algebraMap (reesS K n) C_P (reesIncl n A s.val * (Family.t K (Symbol.adic n) * c'))
      congr 1; rw [map_mul, ← hc']; ring
    · intro hx
      rcases Ideal.mem_span_singleton.mp hx with ⟨q, rfl⟩
      rw [map_mul, hspec_πC, zero_mul]
  have hnonunit_iff : ∀ x : C_P, ¬ IsUnit x ↔ x ∈ Ideal.span ({πC} : Set C_P) := by
    intro x
    constructor
    · intro hnu
      obtain ⟨v, hv⟩ := hsqCP x
      have hv_nonunit : ¬ IsUnit v := fun huv => by
        have hsqU : IsUnit (x ^ 2) := hv ▸ huv.map (algebraMap V C_P)
        rw [sq] at hsqU
        exact hnu (isUnit_of_mul_isUnit_left hsqU)
      have hv_mem : v ∈ IsLocalRing.maximalIdeal V := by
        by_contra hnot
        exact hv_nonunit (IsLocalRing.notMem_maximalIdeal.mp hnot)
      rw [hmV, Ideal.mem_span_singleton] at hv_mem
      rcases hv_mem with ⟨w, rfl⟩
      have hx2_mem : x ^ 2 ∈ Ideal.span ({πC} : Set C_P) := by
        rw [← hv, map_mul, Ideal.mem_span_singleton]
        exact ⟨algebraMap V C_P w, rfl⟩
      have hspec2 : (specGen x) ^ 2 = 0 := by
        rw [← map_pow]; exact (hspec_ker (x ^ 2)).mpr hx2_mem
      have hspec0 : specGen x = 0 := hred.eq_zero (specGen x) ⟨2, hspec2⟩
      exact (hspec_ker x).mp hspec0
    · intro hx hu
      have h1 : specGen x = 0 := (hspec_ker x).mpr hx
      have huT : IsUnit (specGen x) := hu.map specGen
      rw [h1] at huT
      exact not_isUnit_zero huT
  let _ : IsLocalRing C_P := IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [mem_nonunits_iff, hnonunit_iff] at ha hb ⊢
    exact Ideal.add_mem _ ha hb
  have hmCP : IsLocalRing.maximalIdeal C_P = Ideal.span ({πC} : Set C_P) := by
    ext x
    change ¬ IsUnit x ↔ _
    exact hnonunit_iff x
  have hVC_inj : Function.Injective (algebraMap V C_P) := by
    intro v₁ v₂ hv
    obtain ⟨r₁, s₁, rfl⟩ := hV_surj v₁
    obtain ⟨r₂, s₂, rfl⟩ := hV_surj v₂
    rw [reesSAtT_algebraMap_mk' n A r₁ s₁, reesSAtT_algebraMap_mk' n A r₂ s₂,
      IsLocalization.mk'_eq_iff_eq] at hv
    obtain ⟨⟨_, ⟨u, hu, rfl⟩⟩, heq⟩ :=
      (IsLocalization.eq_iff_exists (P.primeCompl.map (reesIncl n A).toMonoidHom) C_P).mp hv
    have heq' : u * (s₂.val * r₁) = u * (s₁.val * r₂) := by
      apply reesIncl_injective n A
      rw [map_mul, map_mul, map_mul, map_mul]
      exact heq
    have hu0 : u ≠ 0 := fun h0 => hu (h0.symm ▸ P.zero_mem)
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap (reesA K n A) V) (mul_left_cancel₀ hu0 heq')
  have hπ0 : π ≠ 0 := fun h0 =>
    t_A_ne_zero (K := K) n A (IsLocalization.injective V hleP (h0.trans (map_zero _).symm))
  have hπC0 : πC ≠ 0 := fun h0 => hπ0 (hVC_inj (h0.trans (map_zero _).symm))
  have hsepCP : ∀ x : C_P, (∀ k : ℕ, πC ^ k ∣ x) → x = 0 := by
    intro x hdiv
    obtain ⟨v, hv⟩ := hsqCP x
    have hv0 : v = 0 := hsepV v fun k => by
      obtain ⟨q, hq⟩ := hdiv k
      obtain ⟨w, hw⟩ := hsqCP q
      refine ⟨π ^ k * w, ?_⟩
      apply hVC_inj
      rw [hv, map_mul, map_mul, map_pow, hw, hq, mul_pow]
      change (πC ^ k) ^ 2 * q ^ 2 = πC ^ k * (πC ^ k * q ^ 2)
      ring
    have hx2 : x ^ 2 = 0 := by rw [← hv, hv0, map_zero]
    exact eq_zero_of_pow_eq_zero hx2
  let hDVR : IsDiscreteValuationRing C_P :=
    isDiscreteValuationRing_of_uniformizer πC hπC0 hmCP hsepCP
  exact ⟨hDVR, inferInstance⟩

end CorNormalCone

/-! ## Part 5: Corollary `cor:strong` — UNCONDITIONAL strong `F`-regularity over EVERY
characteristic-two field `K` (including imperfect fields!) -/

section CorStrong

/-- **Very strong `F`-regularity** (`baseline/cohomology.tex` L2596–2598, Hashimoto (2.3)):
for every nonzero `c : R`, there exist `e > 0` and an `R`-linear map `ψ : F_*^e R → R`
(i.e. `ψ : R →+ R` with `ψ (r ^ 2 ^ e * x) = r * ψ x`) sending `c` to `1`. -/
def VeryStronglyFRegular (K R : Type) [Field K] [CommRing R] [Algebra K R] : Prop :=
  ∀ c : R, c ≠ 0 → ∃ (e : ℕ) (ψ : R →+ R), 0 < e ∧ Vertex.FRegular.FLinear e ψ ∧ ψ c = 1

theorem veryStronglyFRegular_iff_strong {K R : Type} [Field K] [CommRing R] [Algebra K R]
    [IsDomain R] [CharP R 2] :
    VeryStronglyFRegular K R ↔ Vertex.FRegular.Strong R := by
  constructor
  · intro h c hc
    obtain ⟨e, ψ, _, hlin, h1⟩ := h c hc
    exact ⟨e, ψ, hlin, h1⟩
  · intro h c hc
    obtain ⟨e, ψ, hpos, hlin, h1⟩ := h.positive c hc
    exact ⟨e, ψ, hpos, hlin, h1⟩

theorem veryStronglyFRegular_of_splittingDomain {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (h : FamilyFields.SplittingDomain R) : VeryStronglyFRegular K R := by
  let _ := h.domain
  let _ := h.char
  exact (veryStronglyFRegular_iff_strong (K := K) (R := R)).mpr h.strong

theorem veryStronglyFRegular_iff_splittingDomain {K R : Type} [Field K] [CommRing R] [Algebra K R]
    [IsDomain R] [CharP R 2] :
    VeryStronglyFRegular K R ↔ FamilyFields.SplittingDomain R :=
  (veryStronglyFRegular_iff_strong (K := K) (R := R)).trans
    ⟨FamilyFields.SplittingDomain.of_strong, FamilyFields.SplittingDomain.strong⟩

theorem VeryStronglyFRegular.of_equiv {K R S : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (e : R ≃+* S) (h : VeryStronglyFRegular K S) :
    VeryStronglyFRegular K R := by
  intro c hc
  have hec : e c ≠ 0 := fun h0 => hc (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨k, ψ, hk, hlin, h1⟩ := h (e c) hec
  refine ⟨k, e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom), hk, ?_, ?_⟩
  · intro r x
    change e.symm (ψ (e (r ^ 2 ^ k * x))) = r * e.symm (ψ (e x))
    rw [map_mul, map_pow, hlin, map_mul, RingEquiv.symm_apply_apply]
  · change e.symm (ψ (e c)) = 1
    rw [h1, map_one]

theorem VeryStronglyFRegular.polynomial {K R : Type} [Field K] [CommRing R] [Algebra K R]
    [IsDomain R] [CharP R 2] (h : VeryStronglyFRegular K R) :
    VeryStronglyFRegular K (Polynomial R) := by
  have hS : Vertex.FRegular.Strong R := (veryStronglyFRegular_iff_strong (K := K)).mp h
  have hP : Vertex.FRegular.Strong (Polynomial R) := strong_polynomial hS
  exact (veryStronglyFRegular_iff_strong (K := K) (R := Polynomial R)).mpr hP

/-- **Arbitrary-field descent of `VeryStronglyFRegular`** (`baseline/cohomology.tex` L2601–2611):
if `L / K` is ANY field extension (even when `K` is imperfect!) and `i : R →+* S` satisfies
`Scalar.Extends K L i`, then `VeryStronglyFRegular L S` descends to `VeryStronglyFRegular K R`
by composing with `hi.part u` for a `K`-linear retraction `u : L →ₗ[K] K` with `u 1 = 1`
(obtained from `Module.Projective.exists_dual_eq_one`). -/
theorem VeryStronglyFRegular.descend_extends {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {i : R →+* S} (hi : Scalar.Extends K L i) (hS : VeryStronglyFRegular L S) :
    VeryStronglyFRegular K R := by
  obtain ⟨u, hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  intro c hc
  have hic : i c ≠ 0 := fun h0 => hc (hi.injective (h0.trans (map_zero i).symm))
  obtain ⟨e, ψ, he, hlin, hψc⟩ := hS (i c) hic
  refine ⟨e, (hi.part u).comp (ψ.comp i.toAddMonoidHom), he, ?_, ?_⟩
  · intro r x
    change hi.part u (ψ (i (r ^ 2 ^ e * x))) = r * hi.part u (ψ (i x))
    rw [map_mul, map_pow, hlin, mul_comm (i r), hi.part_mul, mul_comm]
  · change hi.part u (ψ (i c)) = 1
    rw [hψc, ← map_one i, hi.part_apply, hu, one_smul]

/-- Arbitrary-field descent directly from `Vertex.FRegular.Strong S` along `Scalar.Extends K L i`. -/
theorem VeryStronglyFRegular.descend_strong_extends {K L R S : Type} [Field K] [Field L]
    [Algebra K L] [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    [IsDomain S] [CharP S 2]
    {i : R →+* S} (hi : Scalar.Extends K L i) (hS : Vertex.FRegular.Strong S) :
    VeryStronglyFRegular K R :=
  VeryStronglyFRegular.descend_extends hi
    ((veryStronglyFRegular_iff_strong (K := L) (R := S)).mpr hS)

/-- Helper: any `L`-algebra isomorphism `L ⊗[K] R ≃ₐ[L] S` induces `Scalar.Extends K L`. -/
theorem scalar_extends_of_tensorEquiv {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    (e : TensorProduct K L R ≃ₐ[L] S) :
    Scalar.Extends K L
      (e.toRingHom.comp (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom) :=
  ⟨e, fun _ => rfl⟩

section AmbientGroupStrong
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  (G : AffineGroup K A)

/-- **Corollary `cor:strong` for `G.FirstExt` (UNCONDITIONAL over EVERY char-2 field `K`).** -/
theorem cor_strong_firstExt (red : G.Reductive) : VeryStronglyFRegular K G.FirstExt := by
  let L := AlgebraicClosure K
  have hL : (G.extendField L).Reductive := red.extendField L
  have hStrong : CharTwo.StronglyFRegular (G.extendField L).FirstExt :=
    (strongRings L (G.extendField L) hL).1.2
  let _ := hStrong.domain
  let _ := hStrong.char
  exact VeryStronglyFRegular.descend_strong_extends
    (scalar_extends_of_tensorEquiv (G.extendExt L))
    (FamilyFields.SplittingDomain.of_stronglyFRegular hStrong).strong

/-- **Corollary `cor:strong` for `G.H` (UNCONDITIONAL over EVERY char-2 field `K`).** -/
theorem cor_strong_H (red : G.Reductive) : VeryStronglyFRegular K G.H :=
  (cor_strong_firstExt G red).of_equiv G.barExt.toRingEquiv

/-- **Corollary `cor:strong` for `G.T` (UNCONDITIONAL over EVERY char-2 field `K`).** -/
theorem cor_strong_T (red : G.Reductive) : VeryStronglyFRegular K G.T := by
  let L := AlgebraicClosure K
  have hL : (G.extendField L).Reductive := red.extendField L
  have hStrong : CharTwo.StronglyFRegular (G.extendField L).T :=
    (strongRings L (G.extendField L) hL).2.1.2
  let _ := hStrong.domain
  let _ := hStrong.char
  exact VeryStronglyFRegular.descend_strong_extends
    (scalar_extends_of_tensorEquiv (G.extendT L))
    (FamilyFields.SplittingDomain.of_stronglyFRegular hStrong).strong

/-- **Corollary `cor:strong` for `G.tateRees` (UNCONDITIONAL over EVERY char-2 field `K`).** -/
theorem cor_strong_tateRees (red : G.Reductive) : VeryStronglyFRegular K G.tateRees := by
  let L := AlgebraicClosure K
  have hL : (G.extendField L).Reductive := red.extendField L
  have hStrong : CharTwo.StronglyFRegular (G.extendField L).tateRees :=
    (strongRings L (G.extendField L) hL).2.2.1.2
  let _ := hStrong.domain
  let _ := hStrong.char
  exact VeryStronglyFRegular.descend_strong_extends
    (scalar_extends_of_tensorEquiv (FamilyFields.extendTateRees G L))
    (FamilyFields.SplittingDomain.of_stronglyFRegular hStrong).strong

/-- **Corollary `cor:strong` for every scheme fiber `Family.fiberAt G.tateRees P`
(UNCONDITIONAL over EVERY char-2 field `K` and EVERY `P : PrimeSpectrum (Polynomial K)`).** -/
theorem cor_strong_fiberAt (red : G.Reductive) (P : PrimeSpectrum (Polynomial K)) :
    VeryStronglyFRegular P.asIdeal.ResidueField (Family.fiberAt G.tateRees P) :=
  veryStronglyFRegular_of_splittingDomain (FamilyFields.fiber_splittingDomain G red P)

/-- **Bundled Corollary `cor:strong` (UNCONDITIONAL over EVERY characteristic-two field `K`):**
`G.FirstExt`, `G.H`, `G.T`, `G.tateRees`, and EVERY scheme fiber `Family.fiberAt G.tateRees P`
are very strongly `F`-regular. -/
theorem cor_strong (red : G.Reductive) :
    VeryStronglyFRegular K G.FirstExt ∧
    VeryStronglyFRegular K G.H ∧
    VeryStronglyFRegular K G.T ∧
    VeryStronglyFRegular K G.tateRees ∧
    ∀ P : PrimeSpectrum (Polynomial K),
      VeryStronglyFRegular P.asIdeal.ResidueField (Family.fiberAt G.tateRees P) :=
  ⟨cor_strong_firstExt G red, cor_strong_H G red, cor_strong_T G red,
    cor_strong_tateRees G red, cor_strong_fiberAt G red⟩

end AmbientGroupStrong

end CorStrong

/-! ## Axiom Audit -/

-- Part 1: Universal homeomorphism & `ψ : PrimeSpectrum G.Involutions ≃ₜ PrimeSpectrum G.Cone`
#print axioms purelyInseparableHomeomorph
#print axioms purelyInseparableHomeomorphOfCharTwo
#print axioms universalHomeomorph_of_squares
#print axioms psiSpec
#print axioms psiSpec_equivariant
#print axioms psiSpec_equivariant_action
#print axioms psiSpec_preserves_closed_stable
#print axioms psiSpec_preserves_irreducibleComponents
#print axioms psiIdeal_isRadical
#print axioms zeroLocus_psiIdeal
#print axioms psiIdeal_G_stable

-- Part 2: `prop:tangent` & square-zero nilpotents
#print axioms NatGrading.grEquiv
#print axioms NatGrading.constantReesEquiv
#print axioms gr_nilpotent_sq_eq_zero
#print axioms gr_nilpotent_sq_eq_zero_of_charTwo
#print axioms involution_tangentCone_nilpotent_sq_zero
#print axioms phiZ
#print axioms FZ_eq_inter_nZ_pow
#print axioms grFZEquivAZ₀
#print axioms constantReesZEquiv
#print axioms tangentConeZ_nilpotent_sq_zero

-- Part 3: `prop:double` & polynomial persistence
#print axioms HeightFiltration.bifiltrationEquiv
#print axioms HeightFiltration.bifiltrationDegEquiv
#print axioms HeightFiltration.rowEquiv
#print axioms HeightFiltration.doubleReesEquiv
#print axioms HeightFiltration.heightRees_free
#print axioms HeightFiltration.doubleRees_free
#print axioms HeightFiltration.heightReesModZEquivGrW
#print axioms HeightFiltration.doubleReesModZEquivPolyGrW
#print axioms HeightFiltration.doubleReesModZEquivShifted
#print axioms polynomial_isDomain
#print axioms polynomial_finiteType
#print axioms polynomial_isIntegrallyClosed
#print axioms strong_polynomial
#print axioms inducedReesEquivTateRees
#print axioms constantReesEquiv_eq_tateRees
#print axioms groupDoubleReesEquiv
#print axioms groupDoubleRees_free
#print axioms groupBifiltrationEquiv
#print axioms groupRowEquiv

-- Part 4: `cor:normalcone`
#print axioms isDiscreteValuationRing_of_uniformizer
#print axioms dvr_finite_torsionFree_basis
#print axioms reesS_sq_mem_range
#print axioms reesS_isIntegral
#print axioms reesS_finite
#print axioms reesS_isDomain
#print axioms reesA_isDomain
#print axioms reesS_torsionFree_poly
#print axioms reesS_mod_t_equiv_gr
#print axioms reesA_mod_t_equiv_gr
#print axioms span_t_isPrime
#print axioms span_t_height_one
#print axioms localization_at_t_dvr
#print axioms fracRees_finrank_eq_fracS_finrank
#print axioms cor_normalcone_generically_reduced
#print axioms cor_normalcone_dvr_at_generic_special_fiber

-- Part 5: `cor:strong` (unconditional over every char-2 field)
#print axioms veryStronglyFRegular_iff_strong
#print axioms veryStronglyFRegular_iff_splittingDomain
#print axioms VeryStronglyFRegular.of_equiv
#print axioms VeryStronglyFRegular.polynomial
#print axioms VeryStronglyFRegular.descend_extends
#print axioms VeryStronglyFRegular.descend_strong_extends
#print axioms cor_strong_firstExt
#print axioms cor_strong_H
#print axioms cor_strong_T
#print axioms cor_strong_tateRees
#print axioms cor_strong_fiberAt
#print axioms cor_strong

end
end CharTwo.Extension.TangentAndRees
