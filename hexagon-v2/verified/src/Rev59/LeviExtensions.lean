import AstraSprint.Grading
import AstraSprint.Levi
import ExtensionA204.OrbitAndOrdinary
import CharTwo.DerivedScalarAction
import CharTwo.HeightFiltration
import CharTwo.VertexSchemeFlags
import CharTwo.RationalUntwist

/-!
# Levi Factorization, Arbitrary-Field Descent, and Theorem B Good Levi Kernel

This module proves the three main Levi extensions completing `thm:main`, `thm:weights`, and
`lem:hull`(2) of the manuscript:

1. **`factorization_levi`** (over `[IsAlgClosed K]`): combines `AstraSprint.Grading.factorization`
   and `AstraSprint.Levi.levi_fixed_space` directly for any geometric Levi inclusion `hι : IsLevi ι`.
2. **Unconditional arbitrary-field automatic grading & kernel vanishing**
   (`automatic_grading_field`), plus unique graded equivariant factorization both over arbitrary
   characteristic-two fields under `LeviGoodRestriction` (`factorization_field_of_good`) and
   unconditionally over every perfect characteristic-two field via Galois descent
   (`factorization_perfect`).
3. **Theorem B Good Levi Kernel** (`goodFiltrationSub_ker_of_good`, `levi_good_kernel_ext_of_good`,
   `levi_good_kernel_tate_of_good`, `levi_good_kernel_of_good`): over `[IsAlgClosed K]`, under
   `LeviGoodRestriction redG ι dL`, the restriction kernels on both `G.extUntwist` and
   `G.tateUntwist` admit good `L`-filtrations (`GoodFiltrationSub`).
-/

namespace Rev59.LeviExtensions
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Rigidity
open CharTwo.ExtensionA204.SplittingUpgrades CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.AstraSprint
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## Part 1: Levi Factorization over Algebraically Closed Fields -/

section AlgClosedFactorization

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

/-- Automatic grading, kernel vanishing, and unique graded equivariant factorization for any
geometric Levi inclusion `ι : L.Hom G` over an algebraically closed field of characteristic 2. -/
theorem factorization_levi (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : Levi.IsLevi ι)
    (f : G.FirstExt →ₐ[K] L.FirstExt) (hf : L.extAction.Over G.extAction ι f) :
    (∀ (q : ℕ) (a : G.FirstExt), a ∈ G.FirstExtq q → f a ∈ L.FirstExtq q) ∧
    (∀ a : G.FirstExt, ι.pullExt a = 0 → f a = 0) ∧
    ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
      (∀ (q : ℕ) (b : L.FirstExt), b ∈ L.FirstExtq q → ψ b ∈ L.FirstExtq q) ∧
      f = ψ.comp ι.pullExt := by
  obtain ⟨S, hc, hs⟩ := Levi.levi_fixed_space redG hι
  exact Grading.factorization redL redG ι (ι.inj_tangent hι.1) S hc hs f hf

end AlgClosedFactorization

/-! ## Part 2: Arbitrary-Field Automatic Grading, Kernel Vanishing, and Factorization -/

section ArbitraryFieldFactorization

variable {K A B : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

private theorem scalarExt_mem_FirstExtq_iff {C : Type} [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] (H : AffineGroup K C)
    (E : Type) [Field E] [CharP E 2] [Algebra K E] (q : ℕ) (a : H.FirstExt) :
    H.scalarExt E a ∈ (H.extendField E).FirstExtq q ↔ a ∈ H.FirstExtq q := by
  obtain ⟨b, rfl⟩ := H.barExt.surjective a
  rw [H.scalarExt_bar, AffineGroup.barExt_mem_iff, AffineGroup.barExt_mem_iff]
  constructor
  · intro h
    have hc : Bar.component K H.Aug q b = b :=
      (H.scalarBarH_extends E).injective
        ((H.scalarBarH_component E q b).symm.trans (Bar.component_same h))
    rw [← hc]
    exact Bar.component_mem K H.Aug b q
  · exact H.scalarBarH_degree E

/-- Base change of a `K`-algebra homomorphism `f : G.FirstExt →ₐ[K] L.FirstExt` to any field
extension `E / K` of characteristic 2. -/
def extendExtHom (E : Type) [Field E] [CharP E 2] [Algebra K E]
    (f : G.FirstExt →ₐ[K] L.FirstExt) :
    (G.extendField E).FirstExt →ₐ[E] (L.extendField E).FirstExt :=
  ((L.extendExt E).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id E E) f)).comp
    (G.extendExt E).symm.toAlgHom

theorem extendExtHom_scalar (E : Type) [Field E] [CharP E 2] [Algebra K E]
    (f : G.FirstExt →ₐ[K] L.FirstExt) (a : G.FirstExt) :
    extendExtHom E f (G.scalarExt E a) = L.scalarExt E (f a) := by
  unfold extendExtHom
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  have h1 : (G.extendExt E).symm (G.scalarExt E a) = (1 : E) ⊗ₜ[K] a := by
    apply (G.extendExt E).injective
    rw [AlgEquiv.apply_symm_apply, G.extendExt_tmul, one_smul]
  rw [h1, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, L.extendExt_tmul, one_smul]

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
private theorem lowerDual_scalarExtension (E : Type) [Field E] [CharP E 2] [Algebra K E]
    (ι : L.Hom G) (u : E →ₗ[K] K) (v : (L.extendField E).Dual) :
    G.lowerDual E u ((ι.scalarExtension E).dual v) = ι.dual (L.lowerDual E u v) := by
  apply Dual.ext
  intro b
  rw [G.lowerDual_apply]
  change u (v.lin ((ι.scalarExtension E).pull ((1 : E) ⊗ₜ[K] b))) = (L.lowerDual E u v).lin (ι.pull b)
  rw [L.lowerDual_apply, ι.scalarExtension_pull E 1 b]

omit [CharP K 2] in
private theorem linear_eq_of_scalar_ext {E M₁ N₁ N₂ : Type} [Field E] [Algebra K E]
    [CommRing M₁] [Algebra K M₁] [CommRing N₁] [Algebra E N₁] [AddCommGroup N₂] [Module E N₂]
    {i₁ : M₁ →+* N₁} (h₁ : Scalar.Extends K E i₁)
    (g₁ g₂ : N₁ →ₗ[E] N₂) (hbase : ∀ m : M₁, g₁ (i₁ m) = g₂ (i₁ m)) (x : N₁) :
    g₁ x = g₂ x := by
  obtain ⟨s, hs⟩ := h₁.expand x
  rw [← hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, hbase]

theorem extendExtHom_over (E : Type) [Field E] [CharP E 2] [Algebra K E]
    (ι : L.Hom G) (f : G.FirstExt →ₐ[K] L.FirstExt) (hf : L.extAction.Over G.extAction ι f) :
    (L.extendField E).extAction.Over (G.extendField E).extAction (ι.scalarExtension E)
      (extendExtHom E f) := by
  rw [AlgebraAction.over_action]
  intro v x
  refine linear_eq_of_scalar_ext (G.scalarExt_extends E)
    (((L.extendField E).extAction.rep.action v).comp (extendExtHom E f).toLinearMap)
    ((extendExtHom E f).toLinearMap.comp
      ((G.extendField E).extAction.rep.action ((ι.scalarExtension E).dual v)))
    (fun a => ?_) x
  change (L.extendField E).extAction.rep.action v (extendExtHom E f (G.scalarExt E a)) =
    extendExtHom E f ((G.extendField E).extAction.rep.action ((ι.scalarExtension E).dual v) (G.scalarExt E a))
  rw [extendExtHom_scalar]
  apply (L.scalarExt_extends E).part_separates
  intro u
  have hL := L.scalarExt_action E u v (f a)
  have hnat := (G.scalarExt_extends E).part_natural (L.scalarExt_extends E) f (extendExtHom E f)
    (extendExtHom_scalar E f) u
    ((G.extendField E).extAction.rep.action ((ι.scalarExtension E).dual v) (G.scalarExt E a))
  have hG := G.scalarExt_action E u ((ι.scalarExtension E).dual v) a
  rw [hL, hnat, hG, lowerDual_scalarExtension E ι u v]
  exact AlgebraAction.over_action.mp hf (L.lowerDual E u v) a

/-- **Unconditional automatic grading and kernel vanishing over ANY field of characteristic 2**
(including imperfect fields): if `ι : L.Hom G` becomes a Levi inclusion over `AlgebraicClosure K`,
then every `L`-equivariant `K`-algebra hom `f : G.FirstExt →ₐ[K] L.FirstExt` automatically
preserves the cohomological grading `FirstExtq` and vanishes on `ker ι.pullExt`. -/
theorem automatic_grading_field (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : Levi.IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (f : G.FirstExt →ₐ[K] L.FirstExt) (hf : L.extAction.Over G.extAction ι f) :
    (∀ (q : ℕ) (a : G.FirstExt), a ∈ G.FirstExtq q → f a ∈ L.FirstExtq q) ∧
    (∀ a : G.FirstExt, ι.pullExt a = 0 → f a = 0) := by
  let E := AlgebraicClosure K
  let fE := extendExtHom E f
  have hfE : (L.extendField E).extAction.Over (G.extendField E).extAction (ι.scalarExtension E) fE :=
    extendExtHom_over E ι f hf
  obtain ⟨hgradeE, hkerE, _⟩ :=
    factorization_levi (redL.extendField E) (redG.extendField E) (ι.scalarExtension E) hι fE hfE
  refine ⟨fun q a ha => ?_, fun a ha => ?_⟩
  · rw [← scalarExt_mem_FirstExtq_iff L E q (f a), ← extendExtHom_scalar E f a]
    exact hgradeE q (G.scalarExt E a) ((scalarExt_mem_FirstExtq_iff G E q a).mpr ha)
  · apply (L.scalarExt_extends E).injective
    rw [map_zero, ← extendExtHom_scalar E f a]
    apply hkerE
    rw [ι.scalarExt_natural E a, ha, map_zero]

/-- **Unique graded equivariant factorization over an arbitrary field of characteristic 2**
under geometric `LeviGoodRestriction`: combines `automatic_grading_field` with
`Levi.surjective_field_of_good`. -/
theorem factorization_field_of_good (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : Levi.IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {F : (L.extendField (AlgebraicClosure K)).Flag} (d : F.Data)
    (hgood : LeviGoodRestriction (redG.extendField (AlgebraicClosure K))
      (ι.scalarExtension (AlgebraicClosure K)) d)
    (f : G.FirstExt →ₐ[K] L.FirstExt) (hf : L.extAction.Over G.extAction ι f) :
    (∀ (q : ℕ) (a : G.FirstExt), a ∈ G.FirstExtq q → f a ∈ L.FirstExtq q) ∧
    (∀ a : G.FirstExt, ι.pullExt a = 0 → f a = 0) ∧
    ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
      (∀ (q : ℕ) (b : L.FirstExt), b ∈ L.FirstExtq q → ψ b ∈ L.FirstExtq q) ∧
      f = ψ.comp ι.pullExt := by
  let E := AlgebraicClosure K
  obtain ⟨hgrade, hker⟩ := automatic_grading_field redL redG ι hι f hf
  obtain ⟨hsurj, _, _⟩ := Levi.surjective_field_of_good redL redG ι hι d hgood
  have hwd : ∀ a₁ a₂ : G.FirstExt, ι.pullExt a₁ = ι.pullExt a₂ → f a₁ = f a₂ := fun a₁ a₂ h => by
    have h0 : f (a₁ - a₂) = 0 := hker (a₁ - a₂) (by rw [map_sub, h, sub_self])
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hsurj' := hsurj
  choose s hs using hsurj'
  let ψ : L.FirstExt →ₐ[K] L.FirstExt :=
    { toFun := fun b => f (s b)
      map_one' := (hwd (s 1) 1 (by rw [hs, map_one])).trans (map_one f)
      map_mul' := fun b₁ b₂ =>
        (hwd (s (b₁ * b₂)) (s b₁ * s b₂) (by rw [hs, map_mul, hs, hs])).trans (map_mul f _ _)
      map_zero' := (hwd (s 0) 0 (by rw [hs, map_zero])).trans (map_zero f)
      map_add' := fun b₁ b₂ =>
        (hwd (s (b₁ + b₂)) (s b₁ + s b₂) (by rw [hs, map_add, hs, hs])).trans (map_add f _ _)
      commutes' := fun c =>
        (hwd (s (algebraMap K L.FirstExt c)) (algebraMap K G.FirstExt c)
          (by rw [hs, AlgHom.commutes])).trans (f.commutes c) }
  have hcomp : f = ψ.comp ι.pullExt := by
    apply AlgHom.ext; intro a
    exact hwd a (s (ι.pullExt a)) (hs (ι.pullExt a)).symm
  have hψ_eq : L.extAction.Equivariant L.extAction ψ := by
    rw [AlgebraAction.equivariant_action]
    intro v b
    obtain ⟨a, rfl⟩ := hsurj b
    have hcomp_a : ∀ x : G.FirstExt, ψ (ι.pullExt x) = f x := fun x =>
      (DFunLike.congr_fun hcomp x).symm
    rw [hcomp_a, AlgebraAction.over_action.mp hf v a, ← hcomp_a,
      AlgebraAction.over_action.mp ι.ext_over v a]
  have hψ_grade : ∀ (q : ℕ) (b : L.FirstExt), b ∈ L.FirstExtq q → ψ b ∈ L.FirstExtq q := by
    obtain ⟨_, _, ψE, ⟨_, hψE_grade, hψE_comp⟩, _⟩ :=
      factorization_levi (redL.extendField E) (redG.extendField E) (ι.scalarExtension E) hι
        (extendExtHom E f) (extendExtHom_over E ι f hf)
    have hψ_ext : ∀ b : L.FirstExt, L.scalarExt E (ψ b) = ψE (L.scalarExt E b) := by
      intro b
      obtain ⟨a, rfl⟩ := hsurj b
      have ha : ψ (ι.pullExt a) = f a := (DFunLike.congr_fun hcomp a).symm
      rw [ha, ← extendExtHom_scalar E f a, hψE_comp, AlgHom.comp_apply,
        ι.scalarExt_natural E a]
    intro q b hb
    rw [← scalarExt_mem_FirstExtq_iff L E q (ψ b), hψ_ext b]
    exact hψE_grade q (L.scalarExt E b) ((scalarExt_mem_FirstExtq_iff L E q b).mpr hb)
  refine ⟨hgrade, hker, ψ, ⟨hψ_eq, hψ_grade, hcomp⟩, ?_⟩
  rintro ψ' ⟨_, _, hcomp'⟩
  apply AlgHom.ext; intro b
  obtain ⟨a, rfl⟩ := hsurj b
  have h1 := DFunLike.congr_fun hcomp a
  have h2 := DFunLike.congr_fun hcomp' a
  exact (h2.symm.trans h1)

private theorem scalarExt_part_mem_FirstExtq {C : Type} [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] (H : AffineGroup K C)
    (E : Type) [Field E] [CharP E 2] [Algebra K E] (q : ℕ)
    (y : (H.extendField E).FirstExt) (hy : y ∈ (H.extendField E).FirstExtq q)
    (u : E →ₗ[K] K) :
    (H.scalarExt_extends E).part u y ∈ H.FirstExtq q := by
  obtain ⟨h, rfl⟩ := (H.extendField E).barExt.surjective y
  have hh : h ∈ (H.extendField E).Hq q := ((H.extendField E).barExt_mem_iff q h).mp hy
  rw [H.scalarExt_part E u h, H.barExt_mem_iff]
  obtain ⟨t, ht⟩ := (H.scalarBarH_extends E).expand h
  have hcomp : Bar.component E (H.extendField E).Aug q h = h := Bar.component_same hh
  have hpeq : (H.scalarBarH_extends E).part u h =
      ∑ k ∈ t, u (Scalar.basis K E k) •
        Bar.component K H.Aug q
          ((H.scalarBarH_extends E).part ((Scalar.basis K E).coord k) h) := by
    conv_lhs => rw [← hcomp, ← ht]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, H.scalarBarH_component E q, (H.scalarBarH_extends E).part_smul]
  rw [hpeq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Bar.component_mem K H.Aug _ q)

private theorem galoisAct_mem_FirstExtq_aux {C : Type} [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] (H : AffineGroup K C)
    (E : Type) [Field E] [CharP E 2] [Algebra K E]
    (σ : E ≃ₐ[K] E) (q : ℕ) (y : (H.extendField E).FirstExt)
    (hy : y ∈ (H.extendField E).FirstExtq q) :
    galoisAct (H.scalarExt_extends E) σ y ∈ (H.extendField E).FirstExtq q := by
  let y' : (H.extendField E).FirstExt := galoisAct (H.scalarExt_extends E) σ y
  obtain ⟨s, hs⟩ := (H.scalarExt_extends E).expand y'
  have hsum : (∑ k ∈ s, Scalar.basis K E k •
      H.scalarExt E ((H.scalarExt_extends E).part ((Scalar.basis K E).coord k) y')) ∈
      (H.extendField E).FirstExtq q := by
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    have hpk : (H.scalarExt_extends E).part ((Scalar.basis K E).coord k) y' ∈ H.FirstExtq q := by
      dsimp only [y']
      rw [galoisAct_part]
      exact scalarExt_part_mem_FirstExtq H E q y hy _
    exact (scalarExt_mem_FirstExtq_iff H E q _).mpr hpk
  rwa [hs] at hsum

omit [CharP K 2] in
private theorem galois_fixed_descend {E M N : Type} [Field E] [Algebra K E] [IsGalois K E]
    [CommRing M] [Algebra K M] [CommRing N] [Algebra E N]
    {i : M →+* N} (h : Scalar.Extends K E i) (z : N)
    (hz : ∀ σ : E ≃ₐ[K] E, galoisAct h σ z = z) :
    ∃ y : M, i y = z := by
  classical
  let bM := Module.Basis.ofVectorSpace K M
  let eR := TensorProduct.equivFinsuppOfBasisRight (M := E) bM
  let w := eR (h.equiv.symm z)
  have hw_fix : ∀ (idx : _) (σ : E ≃ₐ[K] E), σ (w idx) = w idx := by
    intro idx σ
    have h1 : h.equiv.symm (galoisAct h σ z) =
        Algebra.TensorProduct.congr σ (AlgEquiv.refl : M ≃ₐ[K] M) (h.equiv.symm z) := by
      unfold galoisAct
      simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_apply]
    have h2 := congrArg (fun t => eR (h.equiv.symm t) idx) (hz σ)
    rw [h1] at h2
    have hcomm : ∀ t : E ⊗[K] M,
        eR (Algebra.TensorProduct.congr σ (AlgEquiv.refl : M ≃ₐ[K] M) t) idx =
          σ (eR t idx) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
      | tmul c m =>
        change eR (σ c ⊗ₜ[K] m) idx = σ (eR (c ⊗ₜ[K] m) idx)
        rw [TensorProduct.equivFinsuppOfBasisRight_apply,
          TensorProduct.equivFinsuppOfBasisRight_apply]
        change bM.repr m idx • σ c = σ (bM.repr m idx • c)
        rw [map_smul]
    rwa [hcomm] at h2
  have hw_in_K : ∀ idx, ∃ k : K, algebraMap K E k = w idx := fun idx => by
    have hmem : w idx ∈ IntermediateField.fixedField (⊥ : IntermediateField K E).fixingSubgroup := by
      intro ⟨σ, _⟩; exact hw_fix idx σ
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem
    exact IntermediateField.mem_bot.mp hmem
  choose c hc using hw_in_K
  refine ⟨∑ j ∈ w.support, c j • bM j, ?_⟩
  rw [← h.equiv_one]
  apply h.equiv.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  have hcalc : (1 : E) ⊗ₜ[K] (∑ j ∈ w.support, c j • bM j) =
      ∑ j ∈ w.support, w j ⊗ₜ[K] bM j := by
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one, hc j]
  have heR_inv : eR.symm w = ∑ j ∈ w.support, w j ⊗ₜ[K] bM j :=
    TensorProduct.equivFinsuppOfBasisRight_symm_apply bM w
  rw [hcalc, ← heR_inv, LinearEquiv.symm_apply_apply]

omit [CharP K 2] in
private def descendAlgHom {E M N : Type} [Field E] [Algebra K E]
    [CommRing M] [Algebra K M] [CommRing N] [Algebra E N]
    {i : M →+* N} (h : Scalar.Extends K E i) (ψE : N →ₐ[E] N)
    (ψ_fun : M → M) (hψ : ∀ m : M, i (ψ_fun m) = ψE (i m)) : M →ₐ[K] M :=
  { toFun := ψ_fun
    map_one' := h.injective (by rw [hψ, map_one, map_one])
    map_mul' := fun b₁ b₂ => h.injective (by rw [hψ, map_mul, map_mul, map_mul, hψ, hψ])
    map_zero' := h.injective (by rw [hψ, map_zero, map_zero])
    map_add' := fun b₁ b₂ => h.injective (by rw [hψ, map_add, map_add, map_add, hψ, hψ])
    commutes' := fun c => h.injective (by rw [hψ, h.scalar, AlgHom.commutes]) }

omit [CharP K 2] in
private def liftDual {C : Type} [CommRing C] [Algebra K C]
    (H : AffineGroup K C) (E : Type) [Field E] [Algebra K E] (v : H.Dual) :
    (H.extendField E).Dual :=
  Dual.ofLin (H.extendField E)
    { toFun := fun t => TensorProduct.lift
        { toFun := fun c =>
            { toFun := fun a => c * algebraMap K E (v.lin a)
              map_add' := fun a₁ a₂ => by rw [map_add, map_add, mul_add]
              map_smul' := fun k a => by
                rw [map_smul, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]; ring }
          map_add' := fun c₁ c₂ => LinearMap.ext fun a => by dsimp; ring
          map_smul' := fun k c => LinearMap.ext fun a => by
            dsimp; rw [Algebra.smul_def, Algebra.smul_def]; ring } t
      map_add' := fun t₁ t₂ => map_add _ t₁ t₂
      map_smul' := fun c t => by
        induction t using TensorProduct.inductionOn with
        | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
        | tmul d a =>
          change (c * d) * algebraMap K E (v.lin a) = c * (d * algebraMap K E (v.lin a))
          ring }

omit [CharP K 2] in
private theorem lowerDual_liftDual {C : Type} [CommRing C] [Algebra K C]
    (H : AffineGroup K C) (E : Type) [Field E] [Algebra K E]
    (u : E →ₗ[K] K) (hu : u 1 = 1) (v : H.Dual) :
    H.lowerDual E u (liftDual H E v) = v := by
  apply Dual.ext; intro a
  rw [H.lowerDual_apply]
  have hev : (liftDual H E v).lin ((1 : E) ⊗ₜ[K] a) = algebraMap K E (v.lin a) := by
    unfold liftDual
    rw [Dual.lin_ofLin]
    change (TensorProduct.lift _) ((1 : E) ⊗ₜ[K] a) = algebraMap K E (v.lin a)
    rw [TensorProduct.lift.tmul]
    exact one_mul _
  rw [hev]
  have hlin : u (algebraMap K E (v.lin a)) = v.lin a * u 1 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
  rw [hlin, hu, mul_one]

private theorem extendExtHom_equivariant_self {C : Type} [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] (H : AffineGroup K C) (E : Type) [Field E] [CharP E 2] [Algebra K E]
    (ψ' : H.FirstExt →ₐ[K] H.FirstExt) (hψ'_eq : H.extAction.Equivariant H.extAction ψ') :
    (H.extendField E).extAction.Equivariant (H.extendField E).extAction (extendExtHom E ψ') := by
  have hover : H.extAction.Over H.extAction (Hom.id H) ψ' := by
    rw [AlgebraAction.over_action]
    intro v b
    exact AlgebraAction.equivariant_action.mp hψ'_eq v b
  have hoverE : (H.extendField E).extAction.Over (H.extendField E).extAction
      ((Hom.id H).scalarExtension E) (extendExtHom E ψ') :=
    extendExtHom_over E (Hom.id H) ψ' hover
  rw [AlgebraAction.equivariant_action]
  intro v y
  have h := AlgebraAction.over_action.mp hoverE v y
  have hid : ((Hom.id H).scalarExtension E).dual v = v := by
    apply Dual.ext; intro t
    induction t using TensorProduct.inductionOn with
    | add x z hx hz => rw [map_add, map_add, hx, hz]
    | tmul c a =>
      change v.lin (((Hom.id H).scalarExtension E).pull (c ⊗ₜ[K] a)) = v.lin (c ⊗ₜ[K] a)
      rw [(Hom.id H).scalarExtension_pull E c a]; rfl
  rwa [hid] at h

private theorem extendExtHom_grade_self {C : Type} [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] (H : AffineGroup K C) (E : Type) [Field E] [CharP E 2] [Algebra K E]
    (ψ' : H.FirstExt →ₐ[K] H.FirstExt)
    (hψ'_grade : ∀ (q : ℕ) (b : H.FirstExt), b ∈ H.FirstExtq q → ψ' b ∈ H.FirstExtq q)
    (q : ℕ) (b : (H.extendField E).FirstExt) (hb : b ∈ (H.extendField E).FirstExtq q) :
    extendExtHom E ψ' b ∈ (H.extendField E).FirstExtq q := by
  obtain ⟨s, hs⟩ := (H.scalarExt_extends E).expand b
  have hsum : extendExtHom E ψ' (∑ k ∈ s, Scalar.basis K E k •
      H.scalarExt E ((H.scalarExt_extends E).part ((Scalar.basis K E).coord k) b)) =
      ∑ k ∈ s, Scalar.basis K E k •
        H.scalarExt E (ψ' ((H.scalarExt_extends E).part ((Scalar.basis K E).coord k) b)) := by
    rw [map_sum (extendExtHom E ψ')]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul (extendExtHom E ψ'), extendExtHom_scalar E ψ']
  rw [← hs, hsum]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  exact (scalarExt_mem_FirstExtq_iff H E q _).mpr
    (hψ'_grade q _ (scalarExt_part_mem_FirstExtq H E q b hb _))

omit [CharP K 2] in
private theorem galois_linear_comm_aux {E M N : Type} [Field E] [Algebra K E]
    [CommRing M] [Algebra K M] [CommRing N] [Algebra E N]
    {i : M →+* N} (h : Scalar.Extends K E i) (σ : E ≃ₐ[K] E)
    (f g : N →ₗ[E] N) (hbase : ∀ m : M, galoisAct h σ (f (i m)) = g (i m)) (y : N) :
    galoisAct h σ (f y) = g (galoisAct h σ y) := by
  obtain ⟨s, hs⟩ := h.expand y
  rw [← hs, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, galoisAct_smul, galoisAct_apply_smul, map_smul, hbase]

/-- Galois invariance of the unique Levi factorization `ψE` over any algebraically closed
extension `E / K` (abstract `E` keeps elaboration fast and avoids unfolding `AlgebraicClosure K`). -/
private theorem factorization_galois_invariant (E : Type) [Field E] [CharP E 2] [Algebra K E]
    (ι : L.Hom G) (f : G.FirstExt →ₐ[K] L.FirstExt)
    (ψE : (L.extendField E).FirstExt →ₐ[E] (L.extendField E).FirstExt)
    (hψE_eq : (L.extendField E).extAction.Equivariant (L.extendField E).extAction ψE)
    (hψE_grade : ∀ (q : ℕ) (b : (L.extendField E).FirstExt),
      b ∈ (L.extendField E).FirstExtq q → ψE b ∈ (L.extendField E).FirstExtq q)
    (hψE_comp : extendExtHom E f = ψE.comp (ι.scalarExtension E).pullExt)
    (hψE_uniq : ∀ ψ' : (L.extendField E).FirstExt →ₐ[E] (L.extendField E).FirstExt,
      ((L.extendField E).extAction.Equivariant (L.extendField E).extAction ψ' ∧
        (∀ (q : ℕ) (b : (L.extendField E).FirstExt),
          b ∈ (L.extendField E).FirstExtq q → ψ' b ∈ (L.extendField E).FirstExtq q) ∧
        extendExtHom E f = ψ'.comp (ι.scalarExtension E).pullExt) → ψ' = ψE)
    (σ : E ≃ₐ[K] E) (x : (L.extendField E).FirstExt) :
    galoisAct (L.scalarExt_extends E) σ (ψE x) = ψE (galoisAct (L.scalarExt_extends E) σ x) := by
  let τ := galoisAct (L.scalarExt_extends E) σ
  let τ_inv := galoisAct (L.scalarExt_extends E) σ.symm
  have hτ_lr : ∀ y, τ (τ_inv y) = y := fun y =>
    (congrArg τ (DFunLike.congr_fun (galoisAct_symm (L.scalarExt_extends E) σ) y).symm).trans
      (τ.apply_symm_apply y)
  have hτ_rl : ∀ y, τ_inv (τ y) = y := fun y =>
    (DFunLike.congr_fun (galoisAct_symm (L.scalarExt_extends E) σ) (τ y)).symm.trans
      (τ.symm_apply_apply y)
  let ψσ : (L.extendField E).FirstExt →ₐ[E] (L.extendField E).FirstExt :=
    { toFun := fun y => τ (ψE (τ_inv y))
      map_one' := by rw [map_one, map_one, map_one]
      map_mul' := fun y₁ y₂ => by rw [map_mul, map_mul, map_mul]
      map_zero' := by rw [map_zero, map_zero, map_zero]
      map_add' := fun y₁ y₂ => by rw [map_add, map_add, map_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, galoisAct_smul, map_one,
          map_smul, map_one, galoisAct_smul, map_one, AlgEquiv.apply_symm_apply,
          ← Algebra.algebraMap_eq_smul_one] }
  have hτ_act : ∀ (v : (L.extendField E).Dual) (y : (L.extendField E).FirstExt),
      τ ((L.extendField E).extAction.rep.action v y) =
        (L.extendField E).extAction.rep.action (twistDual L σ v) (τ y) := fun v y =>
    galois_linear_comm_aux (L.scalarExt_extends E) σ
      ((L.extendField E).extAction.rep.action v)
      ((L.extendField E).extAction.rep.action (twistDual L σ v))
      (fun m => by
        apply (L.scalarExt_extends E).part_separates
        intro u
        have h1 := galoisAct_part (L.scalarExt_extends E) σ u
          ((L.extendField E).extAction.rep.action v (L.scalarExt E m))
        have h2 := L.scalarExt_action E (u.comp σ.toLinearMap) v m
        have h3 := L.scalarExt_action E u (twistDual L σ v) m
        rw [h1, h2, h3, lowerDual_twistDual]) y
  have htwist_cancel : ∀ v : (L.extendField E).Dual, twistDual L σ (twistDual L σ.symm v) = v := by
    intro v; apply Dual.ext; intro a
    change σ (σ.symm (v.lin (galoisAct (Scalar.Extends.original K E A) σ.symm.symm
      (galoisAct (Scalar.Extends.original K E A) σ.symm a)))) = v.lin a
    rw [← galoisAct_symm, RingEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]
  have hψσ_eq : (L.extendField E).extAction.Equivariant (L.extendField E).extAction ψσ := by
    rw [AlgebraAction.equivariant_action]
    intro v y
    change (L.extendField E).extAction.rep.action v (τ (ψE (τ_inv y))) =
      τ (ψE (τ_inv ((L.extendField E).extAction.rep.action v y)))
    have h1 : (L.extendField E).extAction.rep.action v (τ (ψE (τ_inv y))) =
        τ ((L.extendField E).extAction.rep.action (twistDual L σ.symm v) (ψE (τ_inv y))) :=
      (congrArg (fun d => (L.extendField E).extAction.rep.action d (τ (ψE (τ_inv y))))
        (htwist_cancel v).symm).trans (hτ_act (twistDual L σ.symm v) (ψE (τ_inv y))).symm
    have h2 : τ ((L.extendField E).extAction.rep.action (twistDual L σ.symm v) (ψE (τ_inv y))) =
        τ (ψE ((L.extendField E).extAction.rep.action (twistDual L σ.symm v) (τ_inv y))) :=
      congrArg τ (AlgebraAction.equivariant_action.mp hψE_eq (twistDual L σ.symm v) (τ_inv y))
    have h3 : (L.extendField E).extAction.rep.action (twistDual L σ.symm v) (τ_inv y) =
        τ_inv ((L.extendField E).extAction.rep.action v y) := by
      apply τ.injective
      have ha := hτ_act (twistDual L σ.symm v) (τ_inv y)
      have hb : (L.extendField E).extAction.rep.action (twistDual L σ (twistDual L σ.symm v))
            (τ (τ_inv y)) = (L.extendField E).extAction.rep.action v y :=
        congrArg₂ (fun d u => (L.extendField E).extAction.rep.action d u) (htwist_cancel v) (hτ_lr y)
      exact ha.trans (hb.trans (hτ_lr ((L.extendField E).extAction.rep.action v y)).symm)
    exact (h1.trans h2).trans (congrArg (fun z => τ (ψE z)) h3)
  have hψσ_grade : ∀ (q : ℕ) (b : (L.extendField E).FirstExt),
      b ∈ (L.extendField E).FirstExtq q → ψσ b ∈ (L.extendField E).FirstExtq q := fun q b hb =>
    galoisAct_mem_FirstExtq_aux L E σ q _
      (hψE_grade q _ (galoisAct_mem_FirstExtq_aux L E σ.symm q b hb))
  have hψσ_comp : extendExtHom E f = ψσ.comp (ι.scalarExtension E).pullExt := by
    apply AlgHom.ext; intro y
    refine linear_eq_of_scalar_ext (G.scalarExt_extends E) (extendExtHom E f).toLinearMap
      (ψσ.comp (ι.scalarExtension E).pullExt).toLinearMap (fun a => ?_) y
    change extendExtHom E f (G.scalarExt E a) =
      τ (ψE (τ_inv ((ι.scalarExtension E).pullExt (G.scalarExt E a))))
    have hA : τ_inv ((ι.scalarExtension E).pullExt (G.scalarExt E a)) =
        (ι.scalarExtension E).pullExt (G.scalarExt E a) := by
      rw [ι.scalarExt_natural E a, galoisAct_apply_i (L.scalarExt_extends E) σ.symm]
    have hB : ψE ((ι.scalarExtension E).pullExt (G.scalarExt E a)) =
        L.scalarExt E (f a) :=
      (DFunLike.congr_fun hψE_comp.symm (G.scalarExt E a)).trans (extendExtHom_scalar E f a)
    rw [extendExtHom_scalar E f a, hA, hB, galoisAct_apply_i (L.scalarExt_extends E) σ]
  have huniq := hψE_uniq ψσ ⟨hψσ_eq, hψσ_grade, hψσ_comp⟩
  have hx' := congrArg (fun g : (L.extendField E).FirstExt →ₐ[E] (L.extendField E).FirstExt => g (τ x)) huniq
  change τ (ψE (τ_inv (τ x))) = ψE (τ x) at hx'
  rwa [hτ_rl] at hx'

/-- Galois descent of the unique Levi factorization from any algebraically closed Galois
extension `E / K` (abstract `E` avoids unfolding `AlgebraicClosure K` during elaboration). -/
private theorem factorization_galois_descend (E : Type) [Field E] [CharP E 2] [Algebra K E]
    [IsGalois K E] [IsAlgClosed E]
    (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : Levi.IsLevi (ι.scalarExtension E))
    (f : G.FirstExt →ₐ[K] L.FirstExt) (hf : L.extAction.Over G.extAction ι f) :
    (∀ (q : ℕ) (a : G.FirstExt), a ∈ G.FirstExtq q → f a ∈ L.FirstExtq q) ∧
    (∀ a : G.FirstExt, ι.pullExt a = 0 → f a = 0) ∧
    ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
      (∀ (q : ℕ) (b : L.FirstExt), b ∈ L.FirstExtq q → ψ b ∈ L.FirstExtq q) ∧
      f = ψ.comp ι.pullExt := by
  classical
  let fE := extendExtHom E f
  have hfE : (L.extendField E).extAction.Over (G.extendField E).extAction (ι.scalarExtension E) fE :=
    extendExtHom_over E ι f hf
  obtain ⟨hgradeE, hkerE, ψE, ⟨hψE_eq, hψE_grade, hψE_comp⟩, hψE_uniq⟩ :=
    factorization_levi (redL.extendField E) (redG.extendField E) (ι.scalarExtension E) hι fE hfE
  have hgrade : ∀ (q : ℕ) (a : G.FirstExt), a ∈ G.FirstExtq q → f a ∈ L.FirstExtq q := fun q a ha => by
    rw [← scalarExt_mem_FirstExtq_iff L E q (f a), ← extendExtHom_scalar E f a]
    exact hgradeE q (G.scalarExt E a) ((scalarExt_mem_FirstExtq_iff G E q a).mpr ha)
  have hker : ∀ a : G.FirstExt, ι.pullExt a = 0 → f a = 0 := fun a ha => by
    apply (L.scalarExt_extends E).injective
    rw [map_zero, ← extendExtHom_scalar E f a]
    apply hkerE
    rw [ι.scalarExt_natural E a, ha, map_zero]
  have hψE_galois : ∀ (σ : E ≃ₐ[K] E) (x : (L.extendField E).FirstExt),
      galoisAct (L.scalarExt_extends E) σ (ψE x) = ψE (galoisAct (L.scalarExt_extends E) σ x) :=
    factorization_galois_invariant E ι f ψE hψE_eq hψE_grade hψE_comp hψE_uniq
  -- Descend `ψE` to `K` via polymorphic `galois_fixed_descend`.
  have himg : ∀ b : L.FirstExt, ∃ y : L.FirstExt, L.scalarExt E y = ψE (L.scalarExt E b) := by
    intro b
    refine galois_fixed_descend (L.scalarExt_extends E) (ψE (L.scalarExt E b)) (fun σ => ?_)
    exact (hψE_galois σ (L.scalarExt E b)).trans
      (congrArg ψE (galoisAct_apply_i (L.scalarExt_extends E) σ b))
  choose ψ_fun hψ_fun using himg
  let ψ : L.FirstExt →ₐ[K] L.FirstExt :=
    descendAlgHom (L.scalarExt_extends E) ψE ψ_fun hψ_fun
  have hψ_ext : ∀ b : L.FirstExt, L.scalarExt E (ψ b) = ψE (L.scalarExt E b) := hψ_fun
  have hψ_ext_eq : extendExtHom E ψ = ψE := by
    apply AlgHom.ext; intro y
    exact linear_eq_of_scalar_ext (L.scalarExt_extends E) (extendExtHom E ψ).toLinearMap
      ψE.toLinearMap (fun m => (extendExtHom_scalar E ψ m).trans (hψ_ext m)) y
  have hψ_eq : L.extAction.Equivariant L.extAction ψ := by
    rw [AlgebraAction.equivariant_action]
    intro v b
    obtain ⟨u, hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
    let vE := liftDual L E v
    have hvE : L.lowerDual E u vE = v := lowerDual_liftDual L E u hu v
    have h1 := L.scalarExt_action E u vE (ψ b)
    have h2 := L.scalarExt_action E u vE b
    rw [hvE] at h1 h2
    have hnat := (L.scalarExt_extends E).part_natural (L.scalarExt_extends E) ψ (extendExtHom E ψ)
      (extendExtHom_scalar E ψ) u ((L.extendField E).extAction.rep.action vE (L.scalarExt E b))
    have hψ_eq_act : (L.extendField E).extAction.rep.action vE (ψE (L.scalarExt E b)) =
        extendExtHom E ψ ((L.extendField E).extAction.rep.action vE (L.scalarExt E b)) :=
      (AlgebraAction.equivariant_action.mp hψE_eq vE (L.scalarExt E b)).trans
        (DFunLike.congr_fun hψ_ext_eq.symm _)
    have hstep1 : L.extAction.rep.action v (ψ b) =
        (L.scalarExt_extends E).part u
          ((L.extendField E).extAction.rep.action vE (ψE (L.scalarExt E b))) :=
      h1.symm.trans (congrArg (fun t => (L.scalarExt_extends E).part u
        ((L.extendField E).extAction.rep.action vE t)) (hψ_ext b))
    have hstep2 : (L.scalarExt_extends E).part u
          ((L.extendField E).extAction.rep.action vE (ψE (L.scalarExt E b))) =
        ψ ((L.scalarExt_extends E).part u
          ((L.extendField E).extAction.rep.action vE (L.scalarExt E b))) :=
      (congrArg ((L.scalarExt_extends E).part u) hψ_eq_act).trans hnat
    exact hstep1.trans (hstep2.trans (congrArg ψ h2))
  have hψ_grade : ∀ (q : ℕ) (b : L.FirstExt), b ∈ L.FirstExtq q → ψ b ∈ L.FirstExtq q := by
    intro q b hb
    rw [← scalarExt_mem_FirstExtq_iff L E q (ψ b), hψ_ext b]
    exact hψE_grade q _ ((scalarExt_mem_FirstExtq_iff L E q b).mpr hb)
  have hψ_comp : f = ψ.comp ι.pullExt := by
    apply AlgHom.ext; intro a
    apply (L.scalarExt_extends E).injective
    exact (extendExtHom_scalar E f a).symm.trans
      ((DFunLike.congr_fun hψE_comp (G.scalarExt E a)).trans
        ((congrArg ψE (ι.scalarExt_natural E a)).trans (hψ_ext (ι.pullExt a)).symm))
  refine ⟨hgrade, hker, ψ, ⟨hψ_eq, hψ_grade, hψ_comp⟩, ?_⟩
  rintro ψ' ⟨hψ'_eq, hψ'_grade, hψ'_comp⟩
  have hψ'E_eq : (L.extendField E).extAction.Equivariant (L.extendField E).extAction
      (extendExtHom E ψ') :=
    extendExtHom_equivariant_self L E ψ' hψ'_eq
  have hψ'E_grade : ∀ (q : ℕ) (b : (L.extendField E).FirstExt),
      b ∈ (L.extendField E).FirstExtq q → extendExtHom E ψ' b ∈ (L.extendField E).FirstExtq q :=
    extendExtHom_grade_self L E ψ' hψ'_grade
  have hψ'E_comp : fE = (extendExtHom E ψ').comp (ι.scalarExtension E).pullExt := by
    apply AlgHom.ext; intro y
    refine linear_eq_of_scalar_ext (G.scalarExt_extends E) fE.toLinearMap
      ((extendExtHom E ψ').comp (ι.scalarExtension E).pullExt).toLinearMap (fun a => ?_) y
    change extendExtHom E f (G.scalarExt E a) =
      extendExtHom E ψ' ((ι.scalarExtension E).pullExt (G.scalarExt E a))
    exact (extendExtHom_scalar E f a).trans
      ((congrArg (L.scalarExt E) (DFunLike.congr_fun hψ'_comp a)).trans
        ((extendExtHom_scalar E ψ' (ι.pullExt a)).symm.trans
          (congrArg (extendExtHom E ψ') (ι.scalarExt_natural E a).symm)))
  have huniq := hψE_uniq (extendExtHom E ψ') ⟨hψ'E_eq, hψ'E_grade, hψ'E_comp⟩
  apply AlgHom.ext; intro b
  apply (L.scalarExt_extends E).injective
  exact (extendExtHom_scalar E ψ' b).symm.trans
    ((DFunLike.congr_fun huniq (L.scalarExt E b)).trans (hψ_ext b).symm)

/-- **Unconditional unique graded equivariant factorization over EVERY perfect field of
characteristic 2** (WITHOUT assuming `LeviGoodRestriction`): Galois invariance and descent of the
unique algebraically-closed factorization `ψ_K̄`. -/
theorem factorization_perfect [PerfectField K] (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : Levi.IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (f : G.FirstExt →ₐ[K] L.FirstExt) (hf : L.extAction.Over G.extAction ι f) :
    (∀ (q : ℕ) (a : G.FirstExt), a ∈ G.FirstExtq q → f a ∈ L.FirstExtq q) ∧
    (∀ a : G.FirstExt, ι.pullExt a = 0 → f a = 0) ∧
    ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
      (∀ (q : ℕ) (b : L.FirstExt), b ∈ L.FirstExtq q → ψ b ∈ L.FirstExtq q) ∧
      f = ψ.comp ι.pullExt := by
  have : Algebra.IsSeparable K (AlgebraicClosure K) :=
    ⟨fun x => PerfectField.separable_of_irreducible
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))⟩
  have : IsGalois K (AlgebraicClosure K) := IsGalois.mk
  exact factorization_galois_descend (AlgebraicClosure K) redL redG ι hι f hf

end ArbitraryFieldFactorization

/-! ## Part 3: Theorem B Good Levi Kernel (`lem:hull`(2) and `thm:weights`) -/

section GoodLeviKernel

variable {K A C D : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
  {L : AffineGroup K A} {FL : L.Flag} {dL : FL.Data}

/-! ### Step 3.1: Induced-module & rational subquotient helpers -/

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem nabla_upper_eq_weight (Bcell : BigCell dL.weights)
    {a j : FL.P} {f : dL.nabla a} (hf_ne : f ≠ 0)
    (hu : ∀ u ∈ dL.weights.upper, inducedAct dL.weights a u f = f)
    (hwt : f ∈ dL.weights.eig (inducedAct dL.weights a) j) :
    j = a := by
  have h1 : f.val 1 ≠ 0 := fun hz => hf_ne (Bcell.oppositeCell.zero f hu hz)
  by_contra hne
  obtain ⟨t, ht⟩ := Lattice.separate (K := K) hne
  have hL : (inducedAct dL.weights a (FL.T.τ t) f).val 1 = (character j t : K) * f.val 1 := by
    have hact := (dL.weights.mem_eig _).mp hwt (FL.T.τ t) ⟨t, rfl⟩
    rw [hact]
    change FL.T.χ j (FL.T.τ t) * f.val 1 = (character j t : K) * f.val 1
    rw [FL.T.χ_apply]
  have hR : (inducedAct dL.weights a (FL.T.τ t) f).val 1 = (character a t : K) * f.val 1 := by
    rw [inducedAct_apply, mul_one, ← one_mul (FL.T.τ t)⁻¹, f.property.2.2 1 (FL.T.τ t) ⟨t, rfl⟩]
    exact congrArg (· * f.val 1) (FL.T.χ_apply a t)
  exact ht (Units.ext (mul_right_cancel₀ h1 (hL.symm.trans hR)))

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem nabla_weight_bound (Bcell : BigCell dL.weights) (hcon : dL.ContractsBoth)
    {a j : FL.P} {f : dL.nabla a} (hf_ne : f ≠ 0)
    (hwt : f ∈ dL.weights.eig (inducedAct dL.weights a) j) :
    dL.height j ≤ dL.height a ∧ (dL.height j = dL.height a → j = a) := by
  obtain ⟨x, hx⟩ := f.property.1
  change L.regular x = f.val at hx
  have hx_mem : x ∈ dL.inducedSpace a := dL.mem_inducedSpace.mpr (hx.symm ▸ f.property)
  have hx_ne : x ≠ 0 := fun h0 => hf_ne (Subtype.ext (by
    change f.val = 0; rw [← hx, h0, map_zero]))
  have hx_eig : x ∈ dL.weights.eig L.regularL j := by
    intro t ht
    apply Bcell.regular_injective; funext g
    rw [L.regular_left, map_smul, Pi.smul_apply, hx]
    exact congrArg (fun q : dL.nabla a => q.val g) ((dL.weights.mem_eig _).mp hwt t ht)
  have hle : dL.height j ≤ dL.height a := inducedSpace_height Bcell hcon hx_mem hx_eig hx_ne
  refine ⟨hle, fun heq => ?_⟩
  have hx_lvl : x ∈ dL.regular_split.level (dL.height a) := inducedSpace_level Bcell hcon a hx_mem
  have hx_hi : dL.weights.Highest L.regularL j x := by
    have h1 := dL.regular_split.proj_highest Bcell.up hx_lvl heq
    rwa [dL.regular_split.proj_same hx_eig] at h1
  have hf_u : ∀ u ∈ dL.weights.upper, inducedAct dL.weights a u f = f := by
    intro u hu
    apply Subtype.ext; funext g
    rw [inducedAct_apply, ← hx, ← L.regular_left, hx_hi.2 u hu]
  exact nabla_upper_eq_weight Bcell hf_ne hf_u hwt

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem nabla_eval_one_other {a μ : FL.P} {h : dL.nabla a}
    (hh : h ∈ dL.weights.eig (inducedAct dL.weights a) μ) (hne : μ ≠ a) :
    h.val 1 = 0 := by
  obtain ⟨t, ht⟩ := Lattice.separate (K := K) hne
  have hL : (inducedAct dL.weights a (FL.T.τ t) h).val 1 = (character μ t : K) * h.val 1 := by
    rw [(dL.weights.mem_eig _).mp hh (FL.T.τ t) ⟨t, rfl⟩]
    exact congrArg (· * h.val 1) (FL.T.χ_apply μ t)
  have hR : (inducedAct dL.weights a (FL.T.τ t) h).val 1 = (character a t : K) * h.val 1 := by
    rw [inducedAct_apply, mul_one, ← one_mul (FL.T.τ t)⁻¹, h.property.2.2 1 (FL.T.τ t) ⟨t, rfl⟩]
    exact congrArg (· * h.val 1) (FL.T.χ_apply a t)
  by_contra h1
  exact ht (Units.ext (mul_right_cancel₀ h1 (hL.symm.trans hR)))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem exists_linearMap_extend {M : Type} [AddCommGroup M] [Module K M]
    (S : Submodule K M) (φ : S →ₗ[K] K) :
    ∃ ψ : M →ₗ[K] K, ∀ x : S, ψ x.val = φ x := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  let e : (S × T) ≃ₗ[K] M := Submodule.prodEquivOfIsCompl S T hT
  refine ⟨(φ.comp (LinearMap.fst K S T)).comp e.symm.toLinearMap, fun x => ?_⟩
  have hx : e (x, 0) = x.val := by change x.val + (0 : T).val = x.val; simp
  rw [← hx, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
    LinearMap.comp_apply, LinearMap.fst_apply]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private def repSubmodule (hd : L.separating) {M : Type} [AddCommGroup M] [Module K M]
    (V : L.Representation M) (S : Submodule K M)
    (hs : ∀ (g : L.Point K), ∀ x ∈ S, V.onPoints g x ∈ S) :
    { W : L.Representation S // W.Intertwines V S.subtype } := by
  have hact : ∀ (u : L.Dual) (x : S), V.action u (S.subtype x) ∈ S.subtype.range := fun u x => by
    rw [Submodule.range_subtype]
    exact Representation.stable_of_points hd V S hs x.property u
  exact ⟨(Representation.induce V S.subtype S.subtype_injective hact).choose,
    (Representation.induce V S.subtype S.subtype_injective hact).choose_spec⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private def repQuotient (hd : L.separating) {M : Type} [AddCommGroup M] [Module K M]
    (V : L.Representation M) (S : Submodule K M)
    (hs : ∀ (g : L.Point K), ∀ x ∈ S, V.onPoints g x ∈ S) :
    { W : L.Representation (M ⧸ S) // V.Intertwines W S.mkQ } := by
  have hker : S ≤ LinearMap.ker ((TensorProduct.map S.mkQ LinearMap.id).comp V.coact) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    apply hd.tensor
    intro g
    rw [Bar.FiniteGroup.slice_map, map_zero]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hs g x hx)
  let ρ : (M ⧸ S) →ₗ[K] (M ⧸ S) ⊗[K] A :=
    Submodule.liftQ S ((TensorProduct.map S.mkQ LinearMap.id).comp V.coact) hker
  have hρ_mk : ∀ x : M, ρ (S.mkQ x) = TensorProduct.map S.mkQ LinearMap.id (V.coact x) :=
    fun _ => rfl
  have hcounit : ∀ z : M ⧸ S, Bar.FiniteGroup.slice L.ε.toLinearMap (ρ z) = z := by
    intro z
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    rw [hρ_mk, Bar.FiniteGroup.slice_map, V.counit]
  have hcoassoc : ∀ z : M ⧸ S,
      TensorProduct.map ρ LinearMap.id (ρ z) =
        (TensorProduct.assoc K (M ⧸ S) A A).symm
          (TensorProduct.map LinearMap.id L.Δ.toLinearMap (ρ z)) := by
    intro z
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    rw [hρ_mk]
    have h1 : TensorProduct.map ρ LinearMap.id (TensorProduct.map S.mkQ LinearMap.id (V.coact x)) =
        TensorProduct.map (TensorProduct.map S.mkQ LinearMap.id) LinearMap.id
          (TensorProduct.map V.coact LinearMap.id (V.coact x)) := by
      generalize V.coact x = t
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul m a => simp only [TensorProduct.map_tmul, LinearMap.id_apply, hρ_mk]
    have h2 : TensorProduct.map (TensorProduct.map S.mkQ LinearMap.id) LinearMap.id
        ((TensorProduct.assoc K M A A).symm
          (TensorProduct.map LinearMap.id L.Δ.toLinearMap (V.coact x))) =
        (TensorProduct.assoc K (M ⧸ S) A A).symm
          (TensorProduct.map LinearMap.id L.Δ.toLinearMap
            (TensorProduct.map S.mkQ LinearMap.id (V.coact x))) := by
      generalize V.coact x = t
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul m a =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply]
        generalize L.Δ.toLinearMap a = u
        induction u using TensorProduct.inductionOn with
        | add c d hc hd' =>
          rw [TensorProduct.tmul_add, map_add, map_add, TensorProduct.tmul_add, map_add, hc, hd']
        | tmul a₁ a₂ => rfl
    rw [h1, V.coassoc, h2]
  let W : L.Representation (M ⧸ S) := ⟨ρ, hcounit, hcoassoc⟩
  refine ⟨W, (Representation.intertwines_points hd V W S.mkQ).mpr fun g x => ?_⟩
  change Bar.FiniteGroup.slice g.eval.toLinearMap (ρ (S.mkQ x)) = S.mkQ (V.onPoints g x)
  rw [hρ_mk, Bar.FiniteGroup.slice_map]
  rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem local_finite_orbit_span {M : Type} [AddCommGroup M] [Module K M]
    (V : L.Representation M) (m₀ : M) :
    let M₀ : Submodule K M := Submodule.span K (Set.range (fun g : L.Point K => V.onPoints g m₀))
    m₀ ∈ M₀ ∧
    (∀ g : L.Point K, ∀ x ∈ M₀, V.onPoints g x ∈ M₀) ∧
    Module.Finite K M₀ := by
  intro M₀
  have hm₀ : m₀ ∈ M₀ := by
    have h1 : V.onPoints 1 m₀ = m₀ := by rw [map_one, one_apply_eq_self]
    exact h1 ▸ Submodule.subset_span ⟨1, rfl⟩
  have hstab : ∀ g : L.Point K, ∀ x ∈ M₀, V.onPoints g x ∈ M₀ := by
    intro g x hx
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact M₀.zero_mem)
      (fun a b _ _ ha hb => by rw [map_add]; exact M₀.add_mem ha hb)
      (fun c a _ ha => by rw [map_smul]; exact M₀.smul_mem c ha) hx
    rintro _ ⟨h, rfl⟩
    rw [← mul_apply_eq_comp, ← map_mul]
    exact Submodule.subset_span ⟨g * h, rfl⟩
  classical
  let e := Module.Basis.ofVectorSpace K A
  obtain ⟨S, hS⟩ := Bar.FiniteGroup.slices_finite e (V.coact m₀)
  let T : Finset M := S.image (fun i => Bar.FiniteGroup.slice (e.coord i) (V.coact m₀))
  have hle : M₀ ≤ Submodule.span K (T : Set M) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    change Bar.FiniteGroup.slice g.eval.toLinearMap (V.coact m₀) ∈ Submodule.span K (T : Set M)
    rw [← hS S (Finset.Subset.refl S), map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Bar.FiniteGroup.slice_simple]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩)))
  have hfinT : Module.Finite K (Submodule.span K (T : Set M)) :=
    Module.Finite.span_of_finite K T.finite_toSet
  exact ⟨hm₀, hstab,
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem finite_sup {M : Type} [AddCommGroup M] [Module K M]
    (P Q : Submodule K M) [Module.Finite K P] [Module.Finite K Q] :
    Module.Finite K ↥(P ⊔ Q) := by
  let f : P × Q →ₗ[K] ↥(P ⊔ Q) :=
    { toFun := fun x => ⟨x.1.val + x.2.val, Submodule.add_mem_sup x.1.property x.2.property⟩
      map_add' := fun _ _ => Subtype.ext (by dsimp; abel)
      map_smul' := fun _ _ => Subtype.ext (by dsimp; rw [smul_add]) }
  refine Module.Finite.of_surjective f fun z => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.property
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩

/-- Core extension lemma via `good_extension_splits_of_height_le`: if `S ≤ T ≤ U` are `L`-stable
submodules of `X`, `p : T →ₗ[K] dL.nabla b` is an `L`-equivariant surjection with kernel `S`, and
every weight vector of `U` of height `> dL.height b` lies in `S`, then `p` extends `L`-equivariantly
to a surjection `q : U →ₗ[K] dL.nabla b`. -/
private theorem extend_good_quotient (redL : L.Reductive) (X : L.AlgebraAction C)
    {S T U : Submodule K C} (_hST : S ≤ T) (hTU : T ≤ U)
    (hS_stab : ∀ g : L.Point K, ∀ x ∈ S, X.act g x ∈ S)
    (hT_stab : ∀ g : L.Point K, ∀ x ∈ T, X.act g x ∈ T)
    (hU_stab : ∀ g : L.Point K, ∀ x ∈ U, X.act g x ∈ U)
    {b : FL.P}
    (p : T →ₗ[K] dL.nabla b) (hp_surj : Function.Surjective p)
    (hp_ker : ∀ x : T, p x = 0 ↔ x.val ∈ S)
    (hp_eq : ∀ (g : L.Point K) (x : T),
      p ⟨X.act g x.val, hT_stab g x.val x.property⟩ = inducedAct dL.weights b g (p x))
    (hU_wt : ∀ (μ : FL.P) (x : C), x ∈ U → x ∈ dL.weight X.rep μ →
      dL.height b < dL.height μ → x ∈ S) :
    ∃ q : U →ₗ[K] dL.nabla b, Function.Surjective q ∧
      (∀ t : T, q ⟨t.val, hTU t.property⟩ = p t) ∧
      ∀ (g : L.Point K) (x : U),
        q ⟨X.act g x.val, hU_stab g x.val x.property⟩ = inducedAct dL.weights b g (q x) := by
  have hsep : L.separating := L.separating_of_smooth redL.smooth
  have hU_rep : ∀ (g : L.Point K), ∀ x ∈ U, X.rep.onPoints g x ∈ U := fun g x hx => by
    rw [X.act_rep]; exact hU_stab g x hx
  obtain ⟨V_U, hVU_int⟩ := repSubmodule hsep X.rep U hU_rep
  have hVU_pts : ∀ (g : L.Point K) (x : U), (V_U.onPoints g x).val = X.act g x.val := fun g x => by
    rw [← X.act_rep]
    exact ((Representation.intertwines_points hsep V_U X.rep U.subtype).mp hVU_int g x).symm
  let S_U : Submodule K U := S.comap U.subtype
  have hSU_stab : ∀ (g : L.Point K), ∀ x ∈ S_U, V_U.onPoints g x ∈ S_U := fun g x hx => by
    change (V_U.onPoints g x).val ∈ S
    rw [hVU_pts]
    exact hS_stab g x.val hx
  obtain ⟨V_Q, hVQ_int⟩ := repQuotient hsep V_U S_U hSU_stab
  have hVQ_pts : ∀ (g : L.Point K) (x : U),
      V_Q.onPoints g (S_U.mkQ x) = S_U.mkQ (V_U.onPoints g x) := fun g x =>
    (Representation.intertwines_points hsep V_U V_Q S_U.mkQ).mp hVQ_int g x
  -- Check that every weight of `V_Q` has height `≤ dL.height b`.
  have hQ_wt : ∀ μ : FL.P, dL.weight V_Q μ ≠ ⊥ → dL.height μ ≤ dL.height b := by
    intro μ hμ
    have hex : ∃ z : U ⧸ S_U, z ∈ dL.weight V_Q μ ∧ z ≠ 0 := by
      by_contra! hall
      exact hμ ((Submodule.eq_bot_iff _).mpr hall)
    obtain ⟨z, hz_wt, hz_ne⟩ := hex
    obtain ⟨u, rfl⟩ := S_U.mkQ_surjective z
    let uμ : U := (dL.split V_U).proj μ u
    have huμ_mk : S_U.mkQ uμ = S_U.mkQ u := by
      have hnat := (dL.split V_U).natural (dL.split V_Q) S_U.mkQ
        (fun t _ y => (hVQ_pts t y).symm) μ u
      exact hnat.trans ((dL.split V_Q).proj_same hz_wt)
    have huμ_notS : uμ.val ∉ S := fun hmem =>
      hz_ne (huμ_mk.symm.trans ((Submodule.Quotient.mk_eq_zero S_U).mpr hmem))
    have huμ_wt : uμ.val ∈ dL.weight X.rep μ := by
      rw [dL.eig_iff]
      intro t
      have h1 := (dL.eig_iff V_U).mp ((dL.split V_U).weight_proj μ u) t
      have h2 := congrArg Subtype.val h1
      simpa only [X.act_rep, ← hVU_pts, Submodule.coe_smul] using h2
    by_contra hgt
    exact huμ_notS (hU_wt μ uμ.val uμ.property huμ_wt (not_le.mp hgt))
  -- Build the `L`-equivariant embedding `i : dL.nabla b →ₗ[K] U ⧸ S_U`.
  let S_T : Submodule K T := S.comap T.subtype
  have hp_le : S_T ≤ LinearMap.ker p := fun x hx => LinearMap.mem_ker.mpr ((hp_ker x).mpr hx)
  let pQ : T ⧸ S_T →ₗ[K] dL.nabla b := Submodule.liftQ S_T p hp_le
  have hpQ_bij : Function.Bijective pQ := by
    refine ⟨(LinearMap.ker_eq_bot).mp (Submodule.eq_bot_iff _ |>.mpr fun z hz => ?_), fun w => ?_⟩
    · obtain ⟨t, rfl⟩ := S_T.mkQ_surjective z
      exact (Submodule.Quotient.mk_eq_zero S_T).mpr ((hp_ker t).mp (LinearMap.mem_ker.mp hz))
    · obtain ⟨t, ht⟩ := hp_surj w
      exact ⟨S_T.mkQ t, ht⟩
  let eT : (T ⧸ S_T) ≃ₗ[K] dL.nabla b := LinearEquiv.ofBijective pQ hpQ_bij
  let j_raw : T →ₗ[K] U ⧸ S_U := S_U.mkQ.comp (Submodule.inclusion hTU)
  have hj_le : S_T ≤ LinearMap.ker j_raw := fun x hx =>
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero S_U).mpr hx)
  let j : T ⧸ S_T →ₗ[K] U ⧸ S_U := Submodule.liftQ S_T j_raw hj_le
  have hj_inj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨t, rfl⟩ := S_T.mkQ_surjective z
    exact (Submodule.Quotient.mk_eq_zero S_T).mpr
      ((Submodule.Quotient.mk_eq_zero S_U).mp (LinearMap.mem_ker.mp hz))
  let i : dL.nabla b →ₗ[K] U ⧸ S_U := j.comp eT.symm.toLinearMap
  have hi_p : ∀ t : T, i (p t) = S_U.mkQ ⟨t.val, hTU t.property⟩ := fun t => by
    change j (eT.symm (eT (S_T.mkQ t))) = _
    rw [eT.symm_apply_apply]
    rfl
  have hi_inj : Function.Injective i := hj_inj.comp eT.symm.injective
  have hi_int : (Induced.rep hsep dL.weights b).Intertwines V_Q i := by
    rw [Representation.intertwines_points hsep]
    intro g w
    obtain ⟨t, rfl⟩ := hp_surj w
    rw [Induced.onPoints, ← hp_eq g t, hi_p, hi_p, hVQ_pts]
    congr 1
    exact Subtype.ext (hVU_pts g ⟨t.val, hTU t.property⟩)
  obtain ⟨r, hr_int, hr_comp⟩ :=
    good_extension_splits_of_height_le redL V_Q b hQ_wt i hi_inj hi_int
  let q : U →ₗ[K] dL.nabla b := r.comp S_U.mkQ
  have hq_ext : ∀ t : T, q ⟨t.val, hTU t.property⟩ = p t := fun t => by
    change r (S_U.mkQ ⟨t.val, hTU t.property⟩) = p t
    rw [← hi_p t, ← LinearMap.comp_apply, hr_comp, LinearMap.id_apply]
  refine ⟨q, fun w => ?_, hq_ext, fun g x => ?_⟩
  · obtain ⟨t, ht⟩ := hp_surj w
    exact ⟨⟨t.val, hTU t.property⟩, (hq_ext t).trans ht⟩
  · have hsub : (⟨X.act g x.val, hU_stab g x.val x.property⟩ : U) = V_U.onPoints g x :=
      Subtype.ext (hVU_pts g x).symm
    change r (S_U.mkQ ⟨X.act g x.val, hU_stab g x.val x.property⟩) = inducedAct dL.weights b g (r (S_U.mkQ x))
    rw [hsub, ← hVQ_pts g x, ← (Representation.intertwines_points hsep V_Q (Induced.rep hsep dL.weights b) r).mp hr_int g (S_U.mkQ x),
      Induced.onPoints]

/-! ### Step 3.2: Finite good chains, sorting by height, and same-height splitting -/

private def GoodStepData (dL : FL.Data) (X : L.AlgebraAction C)
    (S T : Submodule K C) (hT : ∀ g : L.Point K, ∀ x ∈ T, X.act g x ∈ T) (w : FL.P) : Prop :=
  S ≤ T ∧ dL.Dominant w ∧
    ∃ p : T →ₗ[K] dL.nabla w, Function.Surjective p ∧
      (∀ x : T, p x = 0 ↔ x.val ∈ S) ∧
      ∀ (g : L.Point K) (x : T),
        p ⟨X.act g x.val, hT g x.val x.property⟩ = inducedAct dL.weights w g (p x)

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem goodStepData_congr {X : L.AlgebraAction C}
    {S₁ T₁ S₂ T₂ : Submodule K C}
    {hT₁ : ∀ g : L.Point K, ∀ x ∈ T₁, X.act g x ∈ T₁}
    {hT₂ : ∀ g : L.Point K, ∀ x ∈ T₂, X.act g x ∈ T₂}
    {w₁ w₂ : FL.P}
    (hS : S₁ = S₂) (hT : T₁ = T₂) (hw : w₁ = w₂)
    (h : GoodStepData dL X S₁ T₁ hT₁ w₁) : GoodStepData dL X S₂ T₂ hT₂ w₂ := by
  subst hS; subst hT; subst hw; exact h

private theorem goodStep_swap (redL : L.Reductive) (Bcell : BigCell dL.weights) (hcon : dL.ContractsBoth)
    (X : L.AlgebraAction C)
    {S T U : Submodule K C} (hST : S ≤ T) (hTU : T ≤ U)
    (hS_stab : ∀ g : L.Point K, ∀ x ∈ S, X.act g x ∈ S)
    (hT_stab : ∀ g : L.Point K, ∀ x ∈ T, X.act g x ∈ T)
    (hU_stab : ∀ g : L.Point K, ∀ x ∈ U, X.act g x ∈ U)
    {a b : FL.P} (ha_dom : dL.Dominant a) (hb_dom : dL.Dominant b)
    (hle : dL.height a ≤ dL.height b)
    (p₁ : T →ₗ[K] dL.nabla b) (hp₁_surj : Function.Surjective p₁)
    (hp₁_ker : ∀ x : T, p₁ x = 0 ↔ x.val ∈ S)
    (hp₁_eq : ∀ (g : L.Point K) (x : T),
      p₁ ⟨X.act g x.val, hT_stab g x.val x.property⟩ = inducedAct dL.weights b g (p₁ x))
    (p₂ : U →ₗ[K] dL.nabla a) (hp₂_surj : Function.Surjective p₂)
    (hp₂_ker : ∀ x : U, p₂ x = 0 ↔ x.val ∈ T)
    (hp₂_eq : ∀ (g : L.Point K) (x : U),
      p₂ ⟨X.act g x.val, hU_stab g x.val x.property⟩ = inducedAct dL.weights a g (p₂ x)) :
    ∃ (T' : Submodule K C) (hT'_stab : ∀ g : L.Point K, ∀ x ∈ T', X.act g x ∈ T'),
      GoodStepData dL X S T' hT'_stab a ∧ GoodStepData dL X T' U hU_stab b := by
  have hU_wt : ∀ (μ : FL.P) (x : C), x ∈ U → x ∈ dL.weight X.rep μ →
      dL.height b < dL.height μ → x ∈ S := by
    intro μ x hxU hx_wt hgt
    have hxT : x ∈ T := by
      rw [← hp₂_ker ⟨x, hxU⟩]
      by_contra hne
      have hp2_wt : p₂ ⟨x, hxU⟩ ∈ dL.weights.eig (inducedAct dL.weights a) μ := by
        intro t ht
        rw [← hp₂_eq t ⟨x, hxU⟩]
        have hact : X.act t x = dL.weights.χ μ t • x := by
          rw [← X.act_rep]; exact (dL.weights.mem_eig _).mp hx_wt t ht
        have hsub : (⟨X.act t x, hU_stab t x hxU⟩ : U) = dL.weights.χ μ t • ⟨x, hxU⟩ :=
          Subtype.ext hact
        rw [hsub, map_smul]
      have hle_a := (nabla_weight_bound Bcell hcon hne hp2_wt).1
      omega
    rw [← hp₁_ker ⟨x, hxT⟩]
    by_contra hne
    have hp1_wt : p₁ ⟨x, hxT⟩ ∈ dL.weights.eig (inducedAct dL.weights b) μ := by
      intro t ht
      rw [← hp₁_eq t ⟨x, hxT⟩]
      have hact : X.act t x = dL.weights.χ μ t • x := by
        rw [← X.act_rep]; exact (dL.weights.mem_eig _).mp hx_wt t ht
      have hsub : (⟨X.act t x, hT_stab t x hxT⟩ : T) = dL.weights.χ μ t • ⟨x, hxT⟩ :=
        Subtype.ext hact
      rw [hsub, map_smul]
    have hle_b := (nabla_weight_bound Bcell hcon hne hp1_wt).1
    omega
  obtain ⟨q₂, hq₂_surj, hq₂_on_T, hq₂_eq⟩ :=
    extend_good_quotient redL X hST hTU hS_stab hT_stab hU_stab p₁ hp₁_surj hp₁_ker hp₁_eq hU_wt
  let T' : Submodule K C := (LinearMap.ker q₂).map U.subtype
  have hT'_mem : ∀ x : C, x ∈ T' ↔ ∃ hxU : x ∈ U, q₂ ⟨x, hxU⟩ = 0 := by
    intro x
    simp only [T', Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    exact ⟨fun ⟨⟨y, hyU⟩, hy0, h⟩ => h ▸ ⟨hyU, hy0⟩, fun ⟨hxU, hx0⟩ => ⟨⟨x, hxU⟩, hx0, rfl⟩⟩
  have hST' : S ≤ T' := fun x hxS =>
    (hT'_mem x).mpr ⟨hTU (hST hxS), (hq₂_on_T ⟨x, hST hxS⟩).trans ((hp₁_ker ⟨x, hST hxS⟩).mpr hxS)⟩
  have hT'U : T' ≤ U := fun x hx => ((hT'_mem x).mp hx).1
  have hT'_stab : ∀ g : L.Point K, ∀ x ∈ T', X.act g x ∈ T' := fun g x hx => by
    obtain ⟨hxU, hx0⟩ := (hT'_mem x).mp hx
    refine (hT'_mem _).mpr ⟨hU_stab g x hxU, ?_⟩
    rw [hq₂_eq g ⟨x, hxU⟩, hx0, map_zero]
  let q₁ : T' →ₗ[K] dL.nabla a :=
    { toFun := fun x => p₂ ⟨x.val, hT'U x.property⟩
      map_add' := fun x y => map_add p₂ ⟨x.val, hT'U x.property⟩ ⟨y.val, hT'U y.property⟩
      map_smul' := fun c x => map_smul p₂ c ⟨x.val, hT'U x.property⟩ }
  refine ⟨T', hT'_stab, ⟨hST', ha_dom, q₁, ?_, ?_, fun g x => hp₂_eq g ⟨x.val, hT'U x.property⟩⟩,
    ⟨hT'U, hb_dom, q₂, hq₂_surj, fun x => ?_, hq₂_eq⟩⟩
  · intro z
    obtain ⟨u, hu⟩ := hp₂_surj z
    obtain ⟨t, ht⟩ := hp₁_surj (q₂ u)
    have hdiff_U : u.val - t.val ∈ U := Submodule.sub_mem U u.property (hTU t.property)
    have hdiff_T' : u.val - t.val ∈ T' := (hT'_mem _).mpr ⟨hdiff_U, by
      have hsub : (⟨u.val - t.val, hdiff_U⟩ : U) = u - ⟨t.val, hTU t.property⟩ := rfl
      rw [hsub, map_sub, hq₂_on_T t, ht, sub_self]⟩
    refine ⟨⟨u.val - t.val, hdiff_T'⟩, ?_⟩
    change p₂ ⟨u.val - t.val, hdiff_U⟩ = z
    have hsub : (⟨u.val - t.val, hdiff_U⟩ : U) = u - ⟨t.val, hTU t.property⟩ := rfl
    rw [hsub, map_sub, (hp₂_ker ⟨t.val, hTU t.property⟩).mpr t.property, sub_zero, hu]
  · intro x
    change p₂ ⟨x.val, hT'U x.property⟩ = 0 ↔ x.val ∈ S
    rw [hp₂_ker]
    refine ⟨fun hxT => ?_, fun hxS => hST hxS⟩
    obtain ⟨_, hx0⟩ := (hT'_mem x.val).mp x.property
    exact (hp₁_ker ⟨x.val, hxT⟩).mp ((hq₂_on_T ⟨x.val, hxT⟩).symm.trans hx0)
  · rw [hT'_mem]
    exact ⟨fun h0 => ⟨x.property, h0⟩, fun ⟨_, h0⟩ => h0⟩

private structure FiniteGoodChain (dL : FL.Data) (X : L.AlgebraAction C) (n : ℕ) where
  stage : Fin (n + 1) → Submodule K C
  wt : Fin n → FL.P
  zero : stage 0 = ⊥
  stable : ∀ k : Fin (n + 1), ∀ g : L.Point K, ∀ x ∈ stage k, X.act g x ∈ stage k
  step : ∀ k : Fin n, GoodStepData dL X (stage k.castSucc) (stage k.succ) (stable k.succ) (wt k)

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem finiteGoodChain_mono {X : L.AlgebraAction C} {r : ℕ} (ch : FiniteGoodChain dL X r)
    {a b : Fin (r + 1)} (hab : a.val ≤ b.val) : ch.stage a ≤ ch.stage b := by
  have hstep : ∀ d : ℕ, ∀ t : Fin (r + 1), (ht : t.val + d ≤ r) →
      ch.stage t ≤ ch.stage ⟨t.val + d, Nat.lt_succ_of_le ht⟩ := by
    intro d
    induction d with
    | zero => intro t _; exact le_rfl
    | succ d ih =>
      intro t ht
      exact (ih t (by omega)).trans (ch.step ⟨t.val + d, by omega⟩).1
  have hd : a.val + (b.val - a.val) ≤ r := by have := b.isLt; omega
  have h1 := hstep (b.val - a.val) a hd
  have heq : (⟨a.val + (b.val - a.val), Nat.lt_succ_of_le hd⟩ : Fin (r + 1)) = b :=
    Fin.ext (by dsimp; omega)
  rwa [heq] at h1

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem goodFiltration_to_chain (X : L.AlgebraAction C) (J : dL.GoodFiltration X) (n : ℕ) :
    ∃ (r : ℕ) (ch : FiniteGoodChain dL X r), ch.stage (Fin.last r) = J.stage n := by
  induction n with
  | zero =>
    refine ⟨0, {
      stage := fun _ => ⊥
      wt := Fin.elim0
      zero := rfl
      stable := fun _ g x hx => by rw [(Submodule.mem_bot K).mp hx, map_zero]; exact Submodule.zero_mem _
      step := fun k => k.elim0
    }, J.zero.symm⟩
  | succ n ih =>
    obtain ⟨r, ch, htop⟩ := ih
    rcases J.factor n with heq | ⟨a, ha_dom, p, hp_surj, hp_ker, hp_eq⟩
    · exact ⟨r, ch, htop.trans heq⟩
    · let stage' : Fin (r + 2) → Submodule K C := fun k =>
        if h : k.val ≤ r then ch.stage ⟨k.val, Nat.lt_succ_of_le h⟩ else J.stage (n + 1)
      let wt' : Fin (r + 1) → FL.P := fun k =>
        if h : k.val < r then ch.wt ⟨k.val, h⟩ else a
      have hstab' : ∀ k : Fin (r + 2), ∀ g : L.Point K, ∀ x ∈ stage' k, X.act g x ∈ stage' k := by
        intro k g x hx
        dsimp only [stage'] at hx ⊢
        split_ifs at hx ⊢ with h
        · exact ch.stable ⟨k.val, Nat.lt_succ_of_le h⟩ g x hx
        · exact J.stable (n + 1) g x hx
      refine ⟨r + 1, {
        stage := stage'
        wt := wt'
        zero := by dsimp only [stage']; split_ifs with h; exact ch.zero; exact (h (Nat.zero_le r)).elim
        stable := hstab'
        step := fun k => by
          by_cases hk : k.val < r
          · have hs1 : stage' k.castSucc = ch.stage ⟨k.val, by omega⟩ := by
              dsimp only [stage']; split_ifs with h; rfl; dsimp at h; omega
            have hs2 : stage' k.succ = ch.stage ⟨k.val + 1, by omega⟩ := by
              dsimp only [stage']; split_ifs with h; rfl; dsimp at h; omega
            have hwk : wt' k = ch.wt ⟨k.val, hk⟩ := by dsimp only [wt']; split_ifs; rfl
            exact goodStepData_congr hs1.symm hs2.symm hwk.symm (ch.step ⟨k.val, hk⟩)
          · have hkr : k.val = r := by have := k.isLt; omega
            have hs1 : stage' k.castSucc = J.stage n := by
              have h1 : stage' k.castSucc = ch.stage (Fin.last r) := by
                dsimp only [stage']; split_ifs with h; congr 1; exact Fin.ext hkr; dsimp at h; omega
              exact h1.trans htop
            have hs2 : stage' k.succ = J.stage (n + 1) := by
              dsimp only [stage']; split_ifs with h; dsimp at h; omega; rfl
            have hwk : wt' k = a := by dsimp only [wt']; split_ifs; rfl
            exact goodStepData_congr (hT₁ := J.stable (n + 1)) hs1.symm hs2.symm hwk.symm
              ⟨J.mono (Nat.le_succ n), ha_dom, p, hp_surj, hp_ker, hp_eq⟩
      }, by dsimp only [stage']; split_ifs with h; dsimp at h; omega; rfl⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem finiteGoodChain_sort_height [CharP K 2] [Algebra.FiniteType K A]
    (redL : L.Reductive) (Bcell : BigCell dL.weights)
    (hcon : dL.ContractsBoth) (X : L.AlgebraAction C) {r : ℕ} (ch : FiniteGoodChain dL X r) :
    ∃ ch' : FiniteGoodChain dL X r,
      ch'.stage (Fin.last r) = ch.stage (Fin.last r) ∧
      ∀ (j₁ j₂ : Fin r), j₁ ≤ j₂ → dL.height (ch'.wt j₁) ≤ dL.height (ch'.wt j₂) := by
  classical
  have hswap : ∀ (c : FiniteGoodChain dL X r) (k : ℕ) (hk : k + 1 < r),
      dL.height (c.wt ⟨k + 1, hk⟩) ≤ dL.height (c.wt ⟨k, Nat.lt_of_succ_lt hk⟩) →
      ∃ c' : FiniteGoodChain dL X r,
        c'.stage (Fin.last r) = c.stage (Fin.last r) ∧
        (∀ j : Fin r, c'.wt j =
          if j.val = k then c.wt ⟨k + 1, hk⟩
          else if j.val = k + 1 then c.wt ⟨k, Nat.lt_of_succ_lt hk⟩
          else c.wt j) := by
    intro c k hk hle
    let k0 : Fin r := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k1 : Fin r := ⟨k + 1, hk⟩
    have hcs1 : k0.succ = k1.castSucc := Fin.ext rfl
    let S := c.stage k0.castSucc
    let T := c.stage k0.succ
    let U := c.stage k1.succ
    obtain ⟨hST, hb_dom, p₁, hp₁_surj, hp₁_ker, hp₁_eq⟩ := c.step k0
    obtain ⟨hTU, ha_dom, p₂, hp₂_surj, hp₂_ker, hp₂_eq⟩ :=
      goodStepData_congr (hT₂ := c.stable k1.succ) (congrArg c.stage hcs1.symm) rfl rfl (c.step k1)
    obtain ⟨T', hT'_stab, hgood1, hgood2⟩ :=
      goodStep_swap redL Bcell hcon X hST hTU (c.stable k0.castSucc) (c.stable k0.succ)
        (c.stable k1.succ) ha_dom hb_dom hle p₁ hp₁_surj hp₁_ker hp₁_eq p₂ hp₂_surj hp₂_ker hp₂_eq
    let stage' : Fin (r + 1) → Submodule K C := fun j => if j.val = k + 1 then T' else c.stage j
    let wt' : Fin r → FL.P := fun j =>
      if j.val = k then c.wt k1 else if j.val = k + 1 then c.wt k0 else c.wt j
    have hstab' : ∀ j : Fin (r + 1), ∀ g : L.Point K, ∀ x ∈ stage' j, X.act g x ∈ stage' j := by
      intro j g x hx; dsimp only [stage'] at hx ⊢
      split_ifs at hx ⊢ with h; exact hT'_stab g x hx; exact c.stable j g x hx
    refine ⟨{
      stage := stage'
      wt := wt'
      zero := (ite_eq_right (by change (0 : ℕ) ≠ k + 1; omega)).trans c.zero
      stable := hstab'
      step := fun j => by
        by_cases hjk0 : j.val = k
        · have hs1 : stage' j.castSucc = S :=
            (ite_eq_right (by change j.val ≠ k + 1; omega)).trans (congrArg c.stage (Fin.ext hjk0))
          have hs2 : stage' j.succ = T' := ite_eq_left (by change j.val + 1 = k + 1; omega)
          exact goodStepData_congr hs1.symm hs2.symm (ite_eq_left hjk0).symm hgood1
        · by_cases hjk1 : j.val = k + 1
          · have hs1 : stage' j.castSucc = T' := ite_eq_left (by change j.val = k + 1; exact hjk1)
            have hs2 : stage' j.succ = U :=
              (ite_eq_right (by change j.val + 1 ≠ k + 1; omega)).trans
                (congrArg c.stage (Fin.ext (by change j.val + 1 = k + 1 + 1; omega)))
            have hwk : wt' j = c.wt k0 := by dsimp only [wt']; rw [ite_eq_right hjk0, ite_eq_left hjk1]
            exact goodStepData_congr hs1.symm hs2.symm hwk.symm hgood2
          · have hs1 : stage' j.castSucc = c.stage j.castSucc :=
              ite_eq_right (by change j.val ≠ k + 1; exact hjk1)
            have hs2 : stage' j.succ = c.stage j.succ :=
              ite_eq_right (by change j.val + 1 ≠ k + 1; omega)
            have hwk : wt' j = c.wt j := by dsimp only [wt']; rw [ite_eq_right hjk0, ite_eq_right hjk1]
            exact goodStepData_congr hs1.symm hs2.symm hwk.symm (c.step j)
    }, ite_eq_right (by change r ≠ k + 1; omega), fun _ => rfl⟩
  let invCount : FiniteGoodChain dL X r → ℕ := fun c =>
    ((Finset.univ : Finset (Fin r × Fin r)).filter
      (fun p => p.1 < p.2 ∧ dL.height (c.wt p.2) < dL.height (c.wt p.1))).card
  have haux : ∀ (m : ℕ) (c : FiniteGoodChain dL X r),
      c.stage (Fin.last r) = ch.stage (Fin.last r) → invCount c ≤ m →
      ∃ ch' : FiniteGoodChain dL X r,
        ch'.stage (Fin.last r) = ch.stage (Fin.last r) ∧
        ∀ (j₁ j₂ : Fin r), j₁ ≤ j₂ → dL.height (ch'.wt j₁) ≤ dL.height (ch'.wt j₂) := by
    intro m
    induction m with
    | zero =>
      intro c htop hcard
      have hemp : (Finset.univ : Finset (Fin r × Fin r)).filter
          (fun p => p.1 < p.2 ∧ dL.height (c.wt p.2) < dL.height (c.wt p.1)) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      refine ⟨c, htop, fun j₁ j₂ hle => ?_⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · by_contra hgt
        have hmem : (j₁, j₂) ∈ (Finset.univ : Finset (Fin r × Fin r)).filter
            (fun p => p.1 < p.2 ∧ dL.height (c.wt p.2) < dL.height (c.wt p.1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, not_le.mp hgt⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    | succ m ih =>
      intro c htop hcard
      by_cases hsorted : ∀ (k : ℕ) (hk : k + 1 < r),
          dL.height (c.wt ⟨k, Nat.lt_of_succ_lt hk⟩) ≤ dL.height (c.wt ⟨k + 1, hk⟩)
      · refine ⟨c, htop, fun j₁ j₂ hle => ?_⟩
        have hstep : ∀ d : ℕ, ∀ j : Fin r, (hj : j.val + d < r) →
            dL.height (c.wt j) ≤ dL.height (c.wt ⟨j.val + d, hj⟩) := by
          intro d
          induction d with
          | zero => intro j _; exact le_rfl
          | succ d ihd =>
            intro j hj
            exact (ihd j (by omega)).trans (hsorted (j.val + d) hj)
        have hle_val : j₁.val ≤ j₂.val := hle
        have hd : j₁.val + (j₂.val - j₁.val) < r := by have := j₂.isLt; omega
        have hres := hstep (j₂.val - j₁.val) j₁ hd
        have heq : (⟨j₁.val + (j₂.val - j₁.val), hd⟩ : Fin r) = j₂ := Fin.ext (by dsimp; omega)
        rwa [heq] at hres
      · push Not at hsorted
        obtain ⟨k, hk, hgt⟩ := hsorted
        obtain ⟨c', htop', hwt'⟩ := hswap c k hk (le_of_lt hgt)
        let k0 : Fin r := ⟨k, Nat.lt_of_succ_lt hk⟩
        let k1 : Fin r := ⟨k + 1, hk⟩
        let σ : Equiv.Perm (Fin r) := Equiv.swap k0 k1
        have hwt'_σ : ∀ j : Fin r, c'.wt j = c.wt (σ j) := fun j => by
          rw [hwt' j]
          by_cases h1 : j = k0
          · subst h1; rw [ite_eq_left rfl, Equiv.swap_apply_left]
          · by_cases h2 : j = k1
            · subst h2; rw [ite_eq_right (by change k + 1 ≠ k; omega), ite_eq_left rfl, Equiv.swap_apply_right]
            · rw [ite_eq_right (fun h => h1 (Fin.ext h)), ite_eq_right (fun h => h2 (Fin.ext h)),
                Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hswap_lt : ∀ (a b : Fin r), a < b → (a, b) ≠ (k0, k1) → σ a < σ b := by
          intro a b hlt hne
          change a.val < b.val at hlt; change (σ a).val < (σ b).val
          by_cases ha0 : a = k0
          · subst ha0
            have hb1 : b ≠ k1 := fun h => hne (Prod.ext rfl h)
            have hb0 : b ≠ k0 := fun h => by subst h; exact lt_irrefl _ hlt
            have hbv : b.val ≠ k + 1 := fun h => hb1 (Fin.ext h)
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
            change k + 1 < b.val; have : k < b.val := hlt; omega
          · by_cases ha1 : a = k1
            · subst ha1
              have hb0 : b ≠ k0 := fun h => by subst h; change k + 1 < k at hlt; omega
              have hb1 : b ≠ k1 := fun h => by subst h; exact lt_irrefl _ hlt
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
              change k < b.val; have : k + 1 < b.val := hlt; omega
            · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
              have hav0 : a.val ≠ k := fun h => ha0 (Fin.ext h)
              by_cases hb0 : b = k0
              · subst hb0; rw [Equiv.swap_apply_left]; change a.val < k + 1; have : a.val < k := hlt; omega
              · by_cases hb1 : b = k1
                · subst hb1; rw [Equiv.swap_apply_right]; change a.val < k; have : a.val < k + 1 := hlt; omega
                · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]; exact hlt
        have hinv_lt : invCount c' < invCount c := by
          set A := (Finset.univ : Finset (Fin r × Fin r)).filter
            (fun p => p.1 < p.2 ∧ dL.height (c'.wt p.2) < dL.height (c'.wt p.1))
          set B := (Finset.univ : Finset (Fin r × Fin r)).filter
            (fun p => p.1 < p.2 ∧ dL.height (c.wt p.2) < dL.height (c.wt p.1))
          have hk01_B : (k0, k1) ∈ B :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self k, hgt⟩
          have hcard_eq : A.card = (B.erase (k0, k1)).card := by
            apply Finset.card_bij (fun p _ => (σ p.1, σ p.2))
            · intro ⟨a, b⟩ hab
              obtain ⟨_, hlt, hkey_lt⟩ := Finset.mem_filter.mp hab
              rw [hwt'_σ a, hwt'_σ b] at hkey_lt
              have hne_pair : (a, b) ≠ (k0, k1) := by
                intro heq
                have ha : a = k0 := congrArg Prod.fst heq
                have hb : b = k1 := congrArg Prod.snd heq
                subst ha; subst hb
                simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hkey_lt
                change dL.height (c.wt k1) < dL.height (c.wt k0) at hgt
                omega
              have hσ_ne : (σ a, σ b) ≠ (k0, k1) := by
                intro heq
                have ha : a = k1 := by have h1 := congrArg σ (congrArg Prod.fst heq); simpa [σ] using h1
                have hb : b = k0 := by have h2 := congrArg σ (congrArg Prod.snd heq); simpa [σ] using h2
                subst ha; subst hb; change k + 1 < k at hlt; omega
              exact Finset.mem_erase.mpr ⟨hσ_ne,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hswap_lt a b hlt hne_pair, hkey_lt⟩⟩
            · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
              exact Prod.ext (σ.injective (congrArg Prod.fst heq)) (σ.injective (congrArg Prod.snd heq))
            · intro ⟨u, v⟩ huv
              obtain ⟨huv_ne, huv_B⟩ := Finset.mem_erase.mp huv
              obtain ⟨_, hlt, hkey_lt⟩ := Finset.mem_filter.mp huv_B
              refine ⟨(σ u, σ v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hswap_lt u v hlt huv_ne, ?_⟩,
                by simp [σ]⟩
              rw [hwt'_σ (σ u), hwt'_σ (σ v)]; simpa [σ] using hkey_lt
          change A.card < B.card
          rw [hcard_eq]
          exact Finset.card_erase_lt_of_mem hk01_B
        exact ih c' (htop'.trans htop) (by omega)
  exact haux (invCount ch) ch rfl le_rfl

/-- Splitting an equal-height block of a `FiniteGoodChain`: if stages `c_lo ≤ c_hi` all have
height `m` and `ch.stage c_hi ≤ dL.W X.rep m`, then `ch.stage c_hi / ch.stage c_lo` splits
`L`-equivariantly as `∏_{k = c_lo}^{c_hi - 1} dL.nabla (ch.wt k)`. -/
private theorem same_height_chain_split (redL : L.Reductive) (X : L.AlgebraAction C)
    {r : ℕ} (ch : FiniteGoodChain dL X r) (m : ℤ) (c_lo : Fin (r + 1)) :
    ∀ (d : ℕ) (hd : c_lo.val + d ≤ r),
      let c_hi : Fin (r + 1) := ⟨c_lo.val + d, Nat.lt_succ_of_le hd⟩
      ch.stage c_hi ≤ dL.W X.rep m →
      (∀ (j : Fin d), dL.height (ch.wt ⟨c_lo.val + j.val, by omega⟩) = m) →
      ∃ π : ∀ j : Fin d, ch.stage c_hi →ₗ[K] dL.nabla (ch.wt ⟨c_lo.val + j.val, by omega⟩),
        (∀ x : ch.stage c_hi, (∀ j, π j x = 0) ↔ x.val ∈ ch.stage c_lo) ∧
        (∀ (y : ∀ j : Fin d, dL.nabla (ch.wt ⟨c_lo.val + j.val, by omega⟩)),
          ∃ x : ch.stage c_hi, ∀ j, π j x = y j) ∧
        (∀ (j : Fin d) (g : L.Point K) (x : ch.stage c_hi),
          π j ⟨X.act g x.val, ch.stable c_hi g x.val x.property⟩ =
            inducedAct dL.weights (ch.wt ⟨c_lo.val + j.val, by omega⟩) g (π j x)) := by
  intro d
  induction d with
  | zero =>
    intro hd; dsimp only; intro _ _
    have heq : (⟨c_lo.val + 0, Nat.lt_succ_of_le hd⟩ : Fin (r + 1)) = c_lo := Fin.ext (by simp)
    have hstage : ch.stage ⟨c_lo.val + 0, Nat.lt_succ_of_le hd⟩ = ch.stage c_lo := congrArg ch.stage heq
    refine ⟨fun j => j.elim0, fun x => ?_, fun _ => ⟨0, fun j => j.elim0⟩, fun j => j.elim0⟩
    simp only [IsEmpty.forall_iff, true_iff]
    rw [← hstage]
    exact x.property
  | succ d ih =>
    intro hd; dsimp only; intro hle_W hht
    let c_mid : Fin (r + 1) := ⟨c_lo.val + d, by omega⟩
    let c_hi : Fin (r + 1) := ⟨c_lo.val + (d + 1), Nat.lt_succ_of_le hd⟩
    let kf : Fin r := ⟨c_lo.val + d, by omega⟩
    have hmid_eq : kf.castSucc = c_mid := Fin.ext rfl
    have hhi_eq : kf.succ = c_hi := Fin.ext (by dsimp [kf, c_hi]; omega)
    have hstep := goodStepData_congr (hT₂ := ch.stable c_hi) (congrArg ch.stage hmid_eq) (congrArg ch.stage hhi_eq) rfl (ch.step kf)
    obtain ⟨hmid_hi, _, p_last, hp_surj, hp_ker, hp_eq⟩ := hstep
    obtain ⟨π_mid, hπ_ker, hπ_surj, hπ_eq⟩ :=
      ih (by omega) (hmid_hi.trans hle_W) (fun j => hht ⟨j.val, by omega⟩)
    -- Extend each `π_mid j : ch.stage c_mid →ₗ[K] dL.nabla (w j)` to `ch.stage c_hi`!
    have hext : ∀ j : Fin d,
        ∃ q : ch.stage c_hi →ₗ[K] dL.nabla (ch.wt ⟨c_lo.val + j.val, by omega⟩),
          (∀ u : ch.stage c_mid, q ⟨u.val, hmid_hi u.property⟩ = π_mid j u) ∧
          (∀ (g : L.Point K) (x : ch.stage c_hi),
            q ⟨X.act g x.val, ch.stable c_hi g x.val x.property⟩ =
              inducedAct dL.weights (ch.wt ⟨c_lo.val + j.val, by omega⟩) g (q x)) := by
      intro j
      let K_j : Submodule K C := (LinearMap.ker (π_mid j)).map (ch.stage c_mid).subtype
      have hKj_mem : ∀ x : C, x ∈ K_j ↔ ∃ hx : x ∈ ch.stage c_mid, π_mid j ⟨x, hx⟩ = 0 := by
        intro x
        simp only [K_j, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
        exact ⟨fun ⟨⟨y, hy⟩, h0, h⟩ => h ▸ ⟨hy, h0⟩, fun ⟨hx, h0⟩ => ⟨⟨x, hx⟩, h0, rfl⟩⟩
      have hKj_le : K_j ≤ ch.stage c_mid := fun x hx => ((hKj_mem x).mp hx).1
      have hKj_stab : ∀ g : L.Point K, ∀ x ∈ K_j, X.act g x ∈ K_j := fun g x hx => by
        obtain ⟨hx_mid, h0⟩ := (hKj_mem x).mp hx
        refine (hKj_mem _).mpr ⟨ch.stable c_mid g x hx_mid, ?_⟩
        rw [hπ_eq j g ⟨x, hx_mid⟩, h0, map_zero]
      have hπj_surj : Function.Surjective (π_mid j) := fun z => by
        classical
        let y : ∀ l : Fin d, dL.nabla (ch.wt ⟨c_lo.val + l.val, by omega⟩) :=
          fun l => if h : l = j then h ▸ z else 0
        obtain ⟨u, hu⟩ := hπ_surj y
        refine ⟨u, (hu j).trans ?_⟩
        simp [y]
      have hhi_wt : ∀ (μ : FL.P) (x : C), x ∈ ch.stage c_hi → x ∈ dL.weight X.rep μ →
          dL.height (ch.wt ⟨c_lo.val + j.val, by omega⟩) < dL.height μ → x ∈ K_j := by
        intro μ x hx_hi hx_wt hgt
        have hht_j : dL.height (ch.wt ⟨c_lo.val + j.val, by omega⟩) = m := hht ⟨j.val, by omega⟩
        have hx0 : x = 0 := by
          by_contra hne
          have hle_m := dL.W_weight X.rep (hle_W hx_hi) hx_wt hne
          omega
        rw [hx0]; exact K_j.zero_mem
      obtain ⟨q, _, hq_ext, hq_eq⟩ := extend_good_quotient redL X hKj_le hmid_hi hKj_stab
        (ch.stable c_mid) (ch.stable c_hi) (π_mid j) hπj_surj
        (fun x => ⟨fun h0 => (hKj_mem x.val).mpr ⟨x.property, h0⟩,
          fun hmem => ((hKj_mem x.val).mp hmem).2⟩) (hπ_eq j) hhi_wt
      exact ⟨q, hq_ext, hq_eq⟩
    choose q_ext hq_on_mid hq_eq using hext
    let π_hi : ∀ j : Fin (d + 1), ch.stage c_hi →ₗ[K] dL.nabla (ch.wt ⟨c_lo.val + j.val, by omega⟩) :=
      fun j =>
        if hj : j.val < d then q_ext ⟨j.val, hj⟩
        else
          have hjd : j.val = d := by omega
          have hwt : ch.wt ⟨c_lo.val + j.val, by omega⟩ = ch.wt kf := by
            congr 1; exact Fin.ext (by dsimp [kf]; omega)
          hwt ▸ p_last
    refine ⟨π_hi, fun x => ?_, fun y => ?_, fun j g x => ?_⟩
    · constructor
      · intro hall
        have hp0 : p_last x = 0 := by
          have hlast := hall (Fin.last d)
          dsimp only [π_hi] at hlast
          split_ifs at hlast with h
          · exact (Nat.lt_irrefl d h).elim
          · exact hlast
        have hx_mid : x.val ∈ ch.stage c_mid := (hp_ker x).mp hp0
        apply (hπ_ker ⟨x.val, hx_mid⟩).mp
        intro j
        have hj := hall ⟨j.val, by omega⟩
        dsimp only [π_hi] at hj
        split_ifs at hj with h
        · exact (hq_on_mid j ⟨x.val, hx_mid⟩).symm.trans hj
        · exact (h j.isLt).elim
      · intro hx_lo j
        have hx_mid : x.val ∈ ch.stage c_mid :=
          finiteGoodChain_mono ch (by dsimp [c_mid]; omega) hx_lo
        dsimp only [π_hi]
        split_ifs with hj
        · rw [hq_on_mid ⟨j.val, hj⟩ ⟨x.val, hx_mid⟩]
          exact (hπ_ker ⟨x.val, hx_mid⟩).mpr hx_lo ⟨j.val, hj⟩
        · have hjd : j.val = d := by omega
          have hj_eq : j = Fin.last d := Fin.ext hjd
          subst hj_eq
          exact (hp_ker x).mpr hx_mid
    · -- Joint surjectivity
      have hlast_wt : ch.wt ⟨c_lo.val + d, by omega⟩ = ch.wt kf := rfl
      obtain ⟨t, ht⟩ := hp_surj (y (Fin.last d))
      let y_rem : ∀ j : Fin d, dL.nabla (ch.wt ⟨c_lo.val + j.val, by omega⟩) :=
        fun j => y ⟨j.val, by omega⟩ - q_ext j t
      obtain ⟨u, hu⟩ := hπ_surj y_rem
      let x : ch.stage c_hi := t + ⟨u.val, hmid_hi u.property⟩
      refine ⟨x, fun j => ?_⟩
      dsimp only [π_hi]
      split_ifs with hj
      · rw [map_add, hq_on_mid ⟨j.val, hj⟩ u, hu ⟨j.val, hj⟩]
        exact add_sub_cancel _ _
      · have hjd : j.val = d := by omega
        have hj_eq : j = Fin.last d := Fin.ext hjd
        subst hj_eq
        change p_last (t + ⟨u.val, hmid_hi u.property⟩) = y (Fin.last d)
        rw [map_add, (hp_ker ⟨u.val, hmid_hi u.property⟩).mpr u.property, add_zero, ht]
    · dsimp only [π_hi]
      split_ifs with hj
      · exact hq_eq ⟨j.val, hj⟩ g x
      · have hjd : j.val = d := by omega
        have hj_eq : j = Fin.last d := Fin.ext hjd
        subst hj_eq
        exact hp_eq g x

/-! ### Step 3.3: Pure-tensor lifting in `M` and in `ker res` -/

/-- Pure-tensor lifting for any rational `L`-algebra `X_M` with a good filtration `J`:
given `v ∈ dL.W X_M.rep (dL.height lam) ⊓ dL.weight X_M.rep lam` and `f ∈ dL.nabla lam`,
there exists `x ∈ dL.W X_M.rep (dL.height lam)` whose height-`h(lam)` projections along `g⁻¹ • x`
equal `f(g) • v` at weight `lam` and `0` at every other weight of height `h(lam)`. -/
private theorem pure_tensor_lift_of_goodFiltration (redL : L.Reductive) (X_M : L.AlgebraAction C)
    (J : dL.GoodFiltration X_M) (lam : FL.P) (v : C)
    (hv_W : v ∈ dL.W X_M.rep (dL.height lam)) (hv_wt : v ∈ dL.weight X_M.rep lam)
    (f : dL.nabla lam) :
    ∃ x ∈ dL.W X_M.rep (dL.height lam),
      ∀ (μ : FL.P), dL.height μ = dL.height lam → ∀ (g : L.Point K),
        (dL.split X_M.rep).proj μ (X_M.act g⁻¹ x) = if μ = lam then f.val g • v else 0 := by
  classical
  let := redL.domain
  obtain ⟨rank, hr⟩ := root_structure K L redL FL dL
  let ord := rank.ordinary redL hr
  have hcon : dL.ContractsBoth := ord.parameters.contracts ord.positive
  let Bcell : BigCell dL.weights := ord.representative.bigCell hcon ord.dense
  obtain ⟨upM, _⟩ := hcon.rational X_M.rep
  set m := dL.height lam
  have hv_hi : dL.weights.Highest X_M.rep.onPoints lam v := by
    have h1 := (dL.split X_M.rep).proj_highest upM hv_W rfl
    rwa [(dL.split X_M.rep).proj_same hv_wt] at h1
  obtain ⟨N, hv_N⟩ := J.exhaustive v
  obtain ⟨r, ch0, hch0_top⟩ := goodFiltration_to_chain X_M J N
  obtain ⟨ch, hch_top, hch_sorted⟩ := finiteGoodChain_sort_height redL Bcell hcon X_M ch0
  have hv_top : v ∈ ch.stage (Fin.last r) := by rw [hch_top, hch0_top]; exact hv_N
  -- Find cutoffs `c_lo ≤ c_hi` for `< m` and `≤ m`.
  have hex_cut : ∀ (P : ℤ → Prop) [DecidablePred P], (∀ a b, a ≤ b → P b → P a) →
      ∃ c : Fin (r + 1),
        (∀ k : Fin r, k.val < c.val → P (dL.height (ch.wt k))) ∧
        (∀ k : Fin r, c.val ≤ k.val → ¬ P (dL.height (ch.wt k))) := by
    intro P _ hP
    let S_lo := (Finset.univ : Finset (Fin r)).filter (fun k => P (dL.height (ch.wt k)))
    by_cases hemp : S_lo = ∅
    · refine ⟨0, fun k hk => (Nat.not_lt_zero k.val hk).elim, fun k _ hPk => ?_⟩
      have hmem : k ∈ S_lo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPk⟩
      rw [hemp] at hmem; exact Finset.notMem_empty k hmem
    · have hne : S_lo.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let kmax := S_lo.max' hne
      refine ⟨kmax.succ, fun k hk => ?_, fun k hk hPk => ?_⟩
      · exact hP _ _ (hch_sorted k kmax (Nat.le_of_lt_succ hk))
          (Finset.mem_filter.mp (Finset.max'_mem S_lo hne)).2
      · have hle_max : k ≤ kmax := Finset.le_max' S_lo k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPk⟩)
        have h1 : kmax.val + 1 ≤ k.val := hk
        have h2 : k.val ≤ kmax.val := hle_max
        omega
  obtain ⟨c_lo, hlo_lt, hlo_ge⟩ := hex_cut (· < m) (fun a b hab hb => lt_of_le_of_lt hab hb)
  obtain ⟨c_hi, hhi_le, hhi_gt⟩ := hex_cut (· ≤ m) (fun a b hab hb => hab.trans hb)
  have hlo_le_hi : c_lo.val ≤ c_hi.val := by
    by_contra hgt
    have hk_r : c_hi.val < r := by have := c_lo.isLt; omega
    have h1 := hlo_lt ⟨c_hi.val, hk_r⟩ (by change c_hi.val < c_lo.val; omega)
    have h2 := hhi_gt ⟨c_hi.val, hk_r⟩ le_rfl
    omega
  -- Show any prefix whose weights have height `≤ M` lies in `dL.W X_M.rep M`.
  have hstage_le_W : ∀ (c : Fin (r + 1)) (M : ℤ),
      (∀ k : Fin r, k.val < c.val → dL.height (ch.wt k) ≤ M) → ch.stage c ≤ dL.W X_M.rep M := by
    intro c M hM
    have haux : ∀ (k : ℕ) (hk : k ≤ c.val),
        ch.stage ⟨k, Nat.lt_of_le_of_lt hk c.isLt⟩ ≤ dL.W X_M.rep M := by
      intro k
      induction k with
      | zero =>
        intro _
        have hz : ch.stage ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ = ⊥ := ch.zero
        rw [hz]; exact bot_le
      | succ k ih =>
        intro hk
        have hk_r : k < r := by have := c.isLt; omega
        let kf : Fin r := ⟨k, hk_r⟩
        have hprev := ih (by omega)
        have hht_k := hM kf hk
        obtain ⟨_, _, pk, _, hpk_ker, hpk_eq⟩ := ch.step kf
        apply dL.W_maximal X_M.rep (fun g x hx => by rw [X_M.act_rep]; exact ch.stable kf.succ g x hx)
        intro j x hx hxj hx_ne
        by_contra hgt
        have hp_wt : pk ⟨x, hx⟩ ∈ dL.weights.eig (inducedAct dL.weights (ch.wt kf)) j := by
          intro t ht
          rw [← hpk_eq t ⟨x, hx⟩]
          have hact : X_M.act t x = dL.weights.χ j t • x := by
            rw [← X_M.act_rep]; exact (dL.weights.mem_eig _).mp hxj t ht
          have hsub : (⟨X_M.act t x, ch.stable kf.succ t x hx⟩ : ch.stage kf.succ) =
              dL.weights.χ j t • ⟨x, hx⟩ := Subtype.ext hact
          rw [hsub, map_smul]
        have hp0 : pk ⟨x, hx⟩ = 0 := by
          by_contra hne
          have hle_j := (nabla_weight_bound Bcell hcon hne hp_wt).1
          omega
        have hx_prev : x ∈ ch.stage kf.castSucc := (hpk_ker ⟨x, hx⟩).mp hp0
        have hle_M := dL.W_weight X_M.rep (hprev hx_prev) hxj hx_ne
        omega
    exact haux c.val le_rfl
  have hclo_W : ch.stage c_lo ≤ dL.W X_M.rep (m - 1) :=
    hstage_le_W c_lo (m - 1) (fun k hk => by have := hlo_lt k hk; omega)
  have hchi_W : ch.stage c_hi ≤ dL.W X_M.rep m := hstage_le_W c_hi m hhi_le
  -- Descend `v` from `Fin.last r` to `ch.stage c_hi`.
  have hv_hi_mem : v ∈ ch.stage c_hi := by
    have hdown : ∀ (d : ℕ) (hd : c_hi.val + d ≤ r),
        v ∈ ch.stage ⟨c_hi.val + d, Nat.lt_succ_of_le hd⟩ → v ∈ ch.stage c_hi := by
      intro d
      induction d with
      | zero => intro _ h; exact h
      | succ d ih =>
        intro hd hv_mem
        let kf : Fin r := ⟨c_hi.val + d, by omega⟩
        have hgt_k : m < dL.height (ch.wt kf) := not_le.mp (hhi_gt kf (Nat.le_add_right _ _))
        obtain ⟨_, _, pk, _, hpk_ker, hpk_eq⟩ := ch.step kf
        have hpu_u : ∀ u ∈ dL.weights.upper,
            inducedAct dL.weights (ch.wt kf) u (pk ⟨v, hv_mem⟩) = pk ⟨v, hv_mem⟩ := fun u hu => by
          rw [← hpk_eq u ⟨v, hv_mem⟩]
          congr 1; apply Subtype.ext; change X_M.act u v = v; rw [← X_M.act_rep]; exact hv_hi.2 u hu
        have hpu_wt : pk ⟨v, hv_mem⟩ ∈ dL.weights.eig (inducedAct dL.weights (ch.wt kf)) lam := by
          intro t ht
          rw [← hpk_eq t ⟨v, hv_mem⟩]
          have hact : X_M.act t v = dL.weights.χ lam t • v := by
            rw [← X_M.act_rep]; exact (dL.weights.mem_eig _).mp hv_wt t ht
          have hsub : (⟨X_M.act t v, ch.stable kf.succ t v hv_mem⟩ : ch.stage kf.succ) =
              dL.weights.χ lam t • ⟨v, hv_mem⟩ := Subtype.ext hact
          rw [hsub, map_smul]
        have hpu0 : pk ⟨v, hv_mem⟩ = 0 := by
          by_contra hne
          have hwt_eq := nabla_upper_eq_weight Bcell hne hpu_u hpu_wt
          rw [← hwt_eq] at hgt_k; exact lt_irrefl _ hgt_k
        exact ih (by omega) ((hpk_ker ⟨v, hv_mem⟩).mp hpu0)
    have htop_eq : (⟨c_hi.val + (r - c_hi.val), by have := c_hi.isLt; omega⟩ : Fin (r + 1)) = Fin.last r :=
      Fin.ext (by dsimp; have := c_hi.isLt; omega)
    exact hdown (r - c_hi.val) (by have := c_hi.isLt; omega) (htop_eq.symm ▸ hv_top)
  -- Split the height-`m` layer `ch.stage c_hi / ch.stage c_lo`.
  let d_len : ℕ := c_hi.val - c_lo.val
  have hd_le : c_lo.val + d_len ≤ r := by have := c_hi.isLt; omega
  have hchi_eq : (⟨c_lo.val + d_len, Nat.lt_succ_of_le hd_le⟩ : Fin (r + 1)) = c_hi :=
    Fin.ext (by dsimp [d_len]; omega)
  have hht_mid : ∀ j : Fin d_len, dL.height (ch.wt ⟨c_lo.val + j.val, by omega⟩) = m := fun j => by
    have h1 : ¬ dL.height (ch.wt ⟨c_lo.val + j.val, by omega⟩) < m := hlo_ge _ (Nat.le_add_right _ _)
    have h2 : dL.height (ch.wt ⟨c_lo.val + j.val, by omega⟩) ≤ m :=
      hhi_le ⟨c_lo.val + j.val, by omega⟩ (by change c_lo.val + j.val < c_hi.val; have := j.isLt; dsimp [d_len] at this; omega)
    omega
  obtain ⟨π, hπ_ker, hπ_surj, hπ_eq⟩ :=
    same_height_chain_split redL X_M ch m c_lo d_len hd_le (hchi_eq.symm ▸ hchi_W) hht_mid
  let v_hi : ch.stage ⟨c_lo.val + d_len, Nat.lt_succ_of_le hd_le⟩ := ⟨v, hchi_eq.symm ▸ hv_hi_mem⟩
  -- Build the target tuple `z_f` in `∏_j dL.nabla (ch.wt (c_lo + j))`.
  let z_f : ∀ j : Fin d_len, dL.nabla (ch.wt ⟨c_lo.val + j.val, by omega⟩) := fun j =>
    if h : ch.wt ⟨c_lo.val + j.val, by omega⟩ = lam then
      ((π j v_hi).val 1) • (h ▸ f)
    else 0
  obtain ⟨x_hi, hx_π⟩ := hπ_surj z_f
  refine ⟨x_hi.val, hchi_W (hchi_eq ▸ x_hi.property), fun μ hμ g => ?_⟩
  -- Verify `w = proj μ (X_M.act g⁻¹ x) - (if μ = lam then f(g) • v else 0) = 0`.
  set rhs : C := if μ = lam then f.val g • v else 0
  have hrhs_mem : rhs ∈ ch.stage ⟨c_lo.val + d_len, Nat.lt_succ_of_le hd_le⟩ := by
    dsimp only [rhs]; split_ifs
    · exact Submodule.smul_mem _ _ v_hi.property
    · exact Submodule.zero_mem _
  have hrhs_wt : rhs ∈ dL.weight X_M.rep μ := by
    dsimp only [rhs]; split_ifs with h
    · subst h; exact Submodule.smul_mem _ _ hv_wt
    · exact Submodule.zero_mem _
  have hact_mem : X_M.act g⁻¹ x_hi.val ∈ ch.stage ⟨c_lo.val + d_len, Nat.lt_succ_of_le hd_le⟩ :=
    ch.stable _ g⁻¹ x_hi.val x_hi.property
  have hproj_mem : (dL.split X_M.rep).proj μ (X_M.act g⁻¹ x_hi.val) ∈
      ch.stage ⟨c_lo.val + d_len, Nat.lt_succ_of_le hd_le⟩ :=
    (dL.split X_M.rep).proj_mem (fun t _ y hy => by rw [X_M.act_rep]; exact ch.stable _ t y hy)
      hact_mem μ
  set w : C := (dL.split X_M.rep).proj μ (X_M.act g⁻¹ x_hi.val) - rhs
  have hw_mem : w ∈ ch.stage ⟨c_lo.val + d_len, Nat.lt_succ_of_le hd_le⟩ :=
    Submodule.sub_mem _ hproj_mem hrhs_mem
  have hw_wt : w ∈ dL.weight X_M.rep μ :=
    Submodule.sub_mem _ ((dL.split X_M.rep).weight_proj μ _) hrhs_wt
  suffices hw_lo : w ∈ ch.stage c_lo by
    have hw_Wprev : w ∈ dL.W X_M.rep (m - 1) := hclo_W hw_lo
    by_contra hne
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
    have hle_prev := dL.W_weight X_M.rep hw_Wprev hw_wt hw_ne
    omega
  -- Show `π j ⟨w, hw_mem⟩ = 0` for every `j : Fin d_len`.
  apply (hπ_ker ⟨w, hw_mem⟩).mp
  intro j
  set a := ch.wt ⟨c_lo.val + j.val, by omega⟩
  have ha_ht : dL.height a = m := hht_mid j
  have hsub : (⟨w, hw_mem⟩ : ch.stage _) = ⟨_, hproj_mem⟩ - ⟨rhs, hrhs_mem⟩ := rfl
  rw [hsub, map_sub, sub_eq_zero]
  -- Helper: for any `y ∈ ch.stage c_hi`, `π j (proj μ y)` is a weight-`μ` vector in `dL.nabla a`.
  have hproj_wt : ∀ (y : ch.stage ⟨c_lo.val + d_len, Nat.lt_succ_of_le hd_le⟩) (ν : FL.P),
      π j ⟨(dL.split X_M.rep).proj ν y.val,
        (dL.split X_M.rep).proj_mem (fun t _ z hz => by rw [X_M.act_rep]; exact ch.stable _ t z hz)
          y.property ν⟩ ∈ dL.weights.eig (inducedAct dL.weights a) ν := by
    intro y ν t ht
    let py : ch.stage ⟨c_lo.val + d_len, Nat.lt_succ_of_le hd_le⟩ :=
      ⟨(dL.split X_M.rep).proj ν y.val,
        (dL.split X_M.rep).proj_mem (fun t _ z hz => by rw [X_M.act_rep]; exact ch.stable _ t z hz)
          y.property ν⟩
    change inducedAct dL.weights a t (π j py) = dL.weights.χ ν t • π j py
    rw [← hπ_eq j t py]
    have hact : X_M.act t py.val = dL.weights.χ ν t • py.val := by
      rw [← X_M.act_rep]; exact (dL.weights.mem_eig _).mp ((dL.split X_M.rep).weight_proj ν y.val) t ht
    have hs : (⟨X_M.act t py.val, ch.stable _ t py.val py.property⟩ :
        ch.stage ⟨c_lo.val + d_len, Nat.lt_succ_of_le hd_le⟩) = dL.weights.χ ν t • py := Subtype.ext hact
    rw [hs, map_smul]
  have hπv_wt : π j v_hi ∈ dL.weights.eig (inducedAct dL.weights a) lam := by
    intro t ht
    rw [← hπ_eq j t v_hi]
    have hact : X_M.act t v_hi.val = dL.weights.χ lam t • v_hi.val := by
      rw [← X_M.act_rep]; exact (dL.weights.mem_eig _).mp hv_wt t ht
    have hs : (⟨X_M.act t v_hi.val, ch.stable _ t v_hi.val v_hi.property⟩ :
        ch.stage ⟨c_lo.val + d_len, Nat.lt_succ_of_le hd_le⟩) = dL.weights.χ lam t • v_hi := Subtype.ext hact
    rw [hs, map_smul]
  have hπv_up : ∀ u ∈ dL.weights.upper, inducedAct dL.weights a u (π j v_hi) = π j v_hi := fun u hu => by
    rw [← hπ_eq j u v_hi]
    congr 1; apply Subtype.ext; change X_M.act u v = v; rw [← X_M.act_rep]; exact hv_hi.2 u hu
  -- Case split on `a = μ`.
  by_cases haμ : a = μ
  · -- When `a = μ`, both sides are `U`-fixed in `dL.nabla a` and agree at `1`!
    by_cases hbot : dL.nabla a = ⊥
    · have h1 : π j ⟨_, hproj_mem⟩ = 0 := Subtype.ext ((Submodule.mem_bot K).mp (hbot ▸ (π j _).property))
      have h2 : π j ⟨rhs, hrhs_mem⟩ = 0 := Subtype.ext ((Submodule.mem_bot K).mp (hbot ▸ (π j _).property))
      rw [h1, h2]
    · obtain ⟨ns⟩ := normal_section Bcell hcon hbot
      have hL_up : ∀ u ∈ dL.weights.upper,
          inducedAct dL.weights a u (π j ⟨_, hproj_mem⟩) = π j ⟨_, hproj_mem⟩ := by
        intro u hu
        rw [← hπ_eq j u _]
        congr 1; apply Subtype.ext
        change X_M.act u ((dL.split X_M.rep).proj μ (X_M.act g⁻¹ x_hi.val)) =
          (dL.split X_M.rep).proj μ (X_M.act g⁻¹ x_hi.val)
        rw [← X_M.act_rep]
        exact ((dL.split X_M.rep).proj_highest upM (dL.W_act X_M (hchi_W (hchi_eq ▸ x_hi.property)) g⁻¹) hμ).2 u hu
      have hL_line : π j ⟨_, hproj_mem⟩ = (π j ⟨_, hproj_mem⟩).val 1 • ns.f :=
        ns.line Bcell.oppositeCell _ hL_up
      -- Compute `(π j ⟨proj μ (g⁻¹ • x), ...⟩).val 1 = (π j x_hi).val g`.
      have hL_eval1 : (π j ⟨_, hproj_mem⟩).val 1 = (π j x_hi).val g := by
        let gx : ch.stage ⟨c_lo.val + d_len, Nat.lt_succ_of_le hd_le⟩ := ⟨X_M.act g⁻¹ x_hi.val, hact_mem⟩
        have hgx_val : (π j gx).val 1 = (π j x_hi).val g := by
          change (π j ⟨X_M.act g⁻¹ x_hi.val, hact_mem⟩).val 1 = _
          rw [hπ_eq j g⁻¹ x_hi, inducedAct_apply, inv_inv, mul_one]
        rw [← hgx_val]
        let sM := dL.split X_M.rep
        have hsum : gx = ∑ ν ∈ sM.support gx.val,
            ⟨sM.proj ν gx.val,
              sM.proj_mem (fun t _ z hz => by rw [X_M.act_rep]; exact ch.stable _ t z hz) gx.property ν⟩ := by
          apply Subtype.ext; rw [Submodule.coe_sum]; exact (sM.sum_proj gx.val).symm
        conv_rhs => rw [hsum, map_sum]
        change _ = (∑ ν ∈ sM.support gx.val, π j _).val 1
        rw [Submodule.coe_sum, Finset.sum_apply]
        by_cases hμS : μ ∈ sM.support gx.val
        · exact (Finset.sum_eq_single μ
            (fun ν _ hνμ => nabla_eval_one_other (hproj_wt gx ν) (fun h => hνμ (h.trans haμ)))
            (fun hnot => (hnot hμS).elim)).symm
        · rw [Finset.sum_eq_zero (fun ν hν =>
            nabla_eval_one_other (hproj_wt gx ν) (fun h => hμS (haμ ▸ h ▸ hν)))]
          have h0 : sM.proj μ gx.val = 0 := sM.zero_outside hμS
          have hs0 : (⟨sM.proj μ gx.val, hproj_mem⟩ : ch.stage _) = 0 := Subtype.ext h0
          rw [hs0, map_zero]; rfl
      rw [hL_line, hL_eval1, hx_π j]
      by_cases hμlam : μ = lam
      · have halam : a = lam := haμ.trans hμlam
        have hRHS_eq : (⟨rhs, hrhs_mem⟩ : ch.stage _) = f.val g • v_hi :=
          Subtype.ext (by change rhs = f.val g • v; dsimp only [rhs]; rw [ite_eq_left hμlam])
        rw [hRHS_eq, map_smul, ns.line Bcell.oppositeCell (π j v_hi) hπv_up, smul_smul]
        dsimp only [z_f]
        rw [dite_eq_left halam]
        have hval : ∀ (b : FL.P) (hb : b = lam) (c : K),
            (c • (hb ▸ f : dL.nabla b)).val g = c * f.val g := by
          rintro _ rfl c; rfl
        rw [hval a halam _, mul_comm]
      · have hane : a ≠ lam := fun h => hμlam (haμ.symm.trans h)
        have hRHS_eq : (⟨rhs, hrhs_mem⟩ : ch.stage _) = 0 :=
          Subtype.ext (by change rhs = 0; dsimp only [rhs]; rw [ite_eq_right hμlam])
        rw [hRHS_eq, map_zero]
        dsimp only [z_f]
        rw [dite_eq_right hane]
        change (0 : K) • ns.f = 0
        rw [zero_smul]
  · -- When `a ≠ μ`, BOTH sides are `0` (weight `μ` cannot occur in `dL.nabla a` at height `m`)!
    have hL0 : π j ⟨_, hproj_mem⟩ = 0 := by
      by_contra hne
      have heq := (nabla_weight_bound Bcell hcon hne (hproj_wt ⟨_, hact_mem⟩ μ)).2 (hμ.trans ha_ht.symm)
      exact haμ heq.symm
    have hR0 : π j ⟨rhs, hrhs_mem⟩ = 0 := by
      by_cases hμlam : μ = lam
      · have hRHS_eq : (⟨rhs, hrhs_mem⟩ : ch.stage _) = f.val g • v_hi :=
          Subtype.ext (by change rhs = f.val g • v; dsimp only [rhs]; rw [ite_eq_left hμlam])
        rw [hRHS_eq, map_smul]
        have hπv0 : π j v_hi = 0 := by
          by_contra hne
          exact haμ ((nabla_upper_eq_weight Bcell hne hπv_up hπv_wt).symm.trans hμlam.symm)
        rw [hπv0, smul_zero]
      · have hRHS_eq : (⟨rhs, hrhs_mem⟩ : ch.stage _) = 0 :=
          Subtype.ext (by change rhs = 0; dsimp only [rhs]; rw [ite_eq_right hμlam])
        rw [hRHS_eq, map_zero]
    rw [hL0, hR0]

/-- Pure-tensor lifting inside `K_sub = ker res` (`lem:hull`(2)): combines
`pure_tensor_lift_of_goodFiltration` with height-strict surjectivity
`surj_of_goodFiltration_and_upperSurj`. -/
private theorem pure_tensor_lift_ker (redL : L.Reductive)
    (X_M : L.AlgebraAction C) (X_N : L.AlgebraAction D)
    (J : dL.GoodFiltration X_M) (uN : dL.UpperIso X_N) (hN : dL.HeightIso X_N)
    (res : C →ₐ[K] D)
    (hres_act : ∀ (g : L.Point K) (x : C), res (X_M.act g x) = X_N.act g (res x))
    (hres_upper : ∀ v ∈ X_N.upperFixed FL, ∃ u ∈ X_M.upperFixed FL, res u = v)
    (lam : FL.P) (v : C) (hv_ker : res v = 0)
    (hv_W : v ∈ dL.W X_M.rep (dL.height lam)) (hv_wt : v ∈ dL.weight X_M.rep lam)
    (f : dL.nabla lam) :
    ∃ x : C, res x = 0 ∧ x ∈ dL.W X_M.rep (dL.height lam) ∧
      ∀ (μ : FL.P), dL.height μ = dL.height lam → ∀ (g : L.Point K),
        (dL.split X_M.rep).proj μ (X_M.act g⁻¹ x) = if μ = lam then f.val g • v else 0 := by
  have hstrict := (surj_of_goodFiltration_and_upperSurj redL X_M X_N J uN hN res hres_act hres_upper).2
  have hres_W : ∀ (m : ℤ) (x : C), x ∈ dL.W X_M.rep m → res x ∈ dL.W X_N.rep m := fun m x hx =>
    (dL.split X_M.rep).level_map (dL.split X_N.rep) res.toLinearMap
      (fun g y => by rw [X_M.act_rep, X_N.act_rep]; exact hres_act g y) hx
  obtain ⟨x, hx_W, hx_proj⟩ := pure_tensor_lift_of_goodFiltration redL X_M J lam v hv_W hv_wt f
  have hresx_W : res x ∈ dL.W X_N.rep (dL.height lam - 1) := by
    intro g μ hμ
    change dL.height lam - 1 < dL.height μ at hμ
    by_cases hgt : dL.height lam < dL.height μ
    · exact hres_W _ x hx_W g μ hgt
    · have heq : dL.height μ = dL.height lam := by omega
      have hnat := (dL.split X_M.rep).natural (dL.split X_N.rep) res.toLinearMap
        (fun t _ y => by rw [X_M.act_rep, X_N.act_rep]; exact hres_act t y) μ (X_M.act g x)
      rw [X_N.act_rep, ← hres_act g x]
      change (dL.split X_N.rep).proj μ (res.toLinearMap (X_M.act g x)) = 0
      rw [← hnat]
      have hgx : X_M.act g x = X_M.act (g⁻¹)⁻¹ x := by rw [inv_inv]
      rw [hgx, hx_proj μ heq g⁻¹]
      split_ifs
      · change res (f.val g⁻¹ • v) = 0; rw [map_smul, hv_ker, smul_zero]
      · exact map_zero res.toLinearMap
  obtain ⟨y, hy_W, hy_res⟩ := hstrict (dL.height lam - 1) (res x) hresx_W
  refine ⟨x - y, by rw [map_sub, hy_res, sub_self],
    Submodule.sub_mem _ hx_W (dL.W_mono X_M.rep (by omega) hy_W), fun μ hμ g => ?_⟩
  rw [map_sub, map_sub]
  have hy0 : (dL.split X_M.rep).proj μ (X_M.act g⁻¹ y) = 0 := by
    rw [← X_M.act_rep]
    exact hy_W g⁻¹ μ (by change dL.height lam - 1 < dL.height μ; omega)
  rw [hy0, sub_zero]
  exact hx_proj μ hμ g

/-! ### Step 3.4: Lemma 3.1(2) (`goodFiltrationSub_ker_of_good`) -/

private def GoodStepSub (dL : FL.Data) (V : L.Representation C) (K_sub : Submodule K C)
    (S T : Submodule K C) : Prop :=
  S ≤ T ∧ T ≤ K_sub ∧ ∃ hT : ∀ g : L.Point K, ∀ x ∈ T, V.onPoints g x ∈ T,
    S = T ∨ ∃ a : FL.P, dL.Dominant a ∧ ∃ q : T →ₗ[K] dL.nabla a,
      Function.Surjective q ∧
      (∀ x : T, q x = 0 ↔ x.val ∈ S) ∧
      ∀ (g : L.Point K) (x : T),
        q ⟨V.onPoints g x.val, hT g x.val x.property⟩ = inducedAct dL.weights a g (q x)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem chain_trans {M : Type} {R : M → M → Prop} {a b c : M}
    (h₁ : Chain R a b) (h₂ : Chain R b c) : Chain R a c := by
  obtain ⟨n₁, f₁, h₁0, h₁n, h₁s⟩ := h₁
  obtain ⟨n₂, f₂, h₂0, h₂n, h₂s⟩ := h₂
  refine ⟨n₁ + n₂, fun i => if i ≤ n₁ then f₁ i else f₂ (i - n₁),
    (ite_eq_left (Nat.zero_le _)).trans h₁0, ?_, fun i hi => ?_⟩
  · dsimp only
    by_cases h0 : n₂ = 0
    · subst h0; simpa using h₁n.trans h₂0.symm |>.trans h₂n
    · rw [ite_eq_right (by omega : ¬ n₁ + n₂ ≤ n₁)]
      simpa [Nat.add_sub_cancel_left] using h₂n
  · dsimp only
    by_cases hlt : i < n₁
    · rw [ite_eq_left (by omega : i ≤ n₁), ite_eq_left (by omega : i + 1 ≤ n₁)]
      exact h₁s i hlt
    · by_cases heq : i = n₁
      · subst heq
        rw [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ i + 1 ≤ i), h₁n, ← h₂0]
        simpa [Nat.add_sub_cancel_left] using h₂s 0 (by omega)
      · rw [ite_eq_right (by omega : ¬ i ≤ n₁), ite_eq_right (by omega : ¬ i + 1 ≤ n₁)]
        have hsub : i + 1 - n₁ = (i - n₁) + 1 := by omega
        rw [hsub]
        exact h₂s (i - n₁) (by omega)

/-- **Manuscript Lemma 3.1(2) (`lem:hull`, L779–790):**
Given an `L`-equivariant algebra homomorphism `res : C →ₐ[K] D` between rational `L`-algebras
`X_M` and `X_N`, if `X_M` admits a good filtration `J : dL.GoodFiltration X_M`, `X_N` admits
`dL.UpperIso X_N` and `dL.HeightIso X_N`, and `res` is surjective on `U_L`-highest vectors,
then `LinearMap.ker res.toLinearMap` admits a good `L`-filtration (`GoodFiltrationSub`). -/
theorem goodFiltrationSub_ker_of_good (redL : L.Reductive)
    (X_M : L.AlgebraAction C) (X_N : L.AlgebraAction D)
    (J : dL.GoodFiltration X_M)
    (uN : dL.UpperIso X_N) (hN : dL.HeightIso X_N)
    (res : C →ₐ[K] D)
    (hres_act : ∀ (g : L.Point K) (x : C), res (X_M.act g x) = X_N.act g (res x))
    (hres_upper : ∀ v ∈ X_N.upperFixed FL, ∃ u ∈ X_M.upperFixed FL, res u = v) :
    Nonempty (GoodFiltrationSub dL X_M.rep (LinearMap.ker res.toLinearMap)) := by
  classical
  let := redL.domain
  obtain ⟨rank, hr⟩ := root_structure K L redL FL dL
  let ord := rank.ordinary redL hr
  have hcon : dL.ContractsBoth := ord.parameters.contracts ord.positive
  let Bcell : BigCell dL.weights := ord.representative.bigCell hcon ord.dense
  obtain ⟨upM, downM⟩ := hcon.rational X_M.rep
  let K_sub : Submodule K C := LinearMap.ker res.toLinearMap
  have hK_stab : ∀ (g : L.Point K), ∀ x ∈ K_sub, X_M.act g x ∈ K_sub := fun g x hx => by
    change res (X_M.act g x) = 0
    rw [hres_act, show res x = 0 from hx, map_zero]
  -- Every nonzero `U_L`-fixed weight vector in `X_M` has dominant weight and `dL.nabla lam ≠ ⊥`.
  have hdom_of_highest : ∀ (lam : FL.P) (v : C), v ≠ 0 →
      dL.weights.Highest X_M.rep.onPoints lam v →
      dL.Dominant lam ∧ ∃ f : dL.nabla lam, f ≠ 0 := by
    intro lam v hv_ne hv_hi
    have hv_wt : v ∈ dL.weight X_M.rep lam := hv_hi.1
    obtain ⟨N, hv_N⟩ := J.exhaustive v
    obtain ⟨r, ch, hch_top⟩ := goodFiltration_to_chain X_M J N
    have hex : ∃ k : ℕ, ∃ hk : k ≤ r, v ∈ ch.stage ⟨k, Nat.lt_succ_of_le hk⟩ :=
      ⟨r, le_rfl, hch_top.symm ▸ hv_N⟩
    let k0 := Nat.find hex
    obtain ⟨hk0_le, hv_k0⟩ := Nat.find_spec hex
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have hk0 : k0 = 0 := by omega
      have hbot : ch.stage ⟨k0, Nat.lt_succ_of_le hk0_le⟩ = ⊥ := by
        have : (⟨k0, Nat.lt_succ_of_le hk0_le⟩ : Fin (r + 1)) = 0 := Fin.ext hk0
        rw [this]; exact ch.zero
      exact hv_ne ((Submodule.mem_bot K).mp (hbot ▸ hv_k0))
    let kf : Fin r := ⟨k0 - 1, by omega⟩
    have hkf_succ : kf.succ = ⟨k0, Nat.lt_succ_of_le hk0_le⟩ := Fin.ext (by dsimp [kf]; omega)
    have hv_not_prev : v ∉ ch.stage kf.castSucc := fun hmem =>
      Nat.find_min hex (by dsimp [kf]; omega : kf.val < k0) ⟨by dsimp [kf]; omega, hmem⟩
    obtain ⟨_, hdom_k, pk, _, hpk_ker, hpk_eq⟩ := ch.step kf
    have hpk_ne : pk ⟨v, hkf_succ.symm ▸ hv_k0⟩ ≠ 0 := fun h0 =>
      hv_not_prev ((hpk_ker _).mp h0)
    have hpk_up : ∀ u ∈ dL.weights.upper,
        inducedAct dL.weights (ch.wt kf) u (pk ⟨v, hkf_succ.symm ▸ hv_k0⟩) =
          pk ⟨v, hkf_succ.symm ▸ hv_k0⟩ := fun u hu => by
      rw [← hpk_eq u _]
      congr 1; apply Subtype.ext; change X_M.act u v = v; rw [← X_M.act_rep]; exact hv_hi.2 u hu
    have hpk_wt : pk ⟨v, hkf_succ.symm ▸ hv_k0⟩ ∈
        dL.weights.eig (inducedAct dL.weights (ch.wt kf)) lam := by
      intro t ht
      let vk : ch.stage kf.succ := ⟨v, hkf_succ.symm ▸ hv_k0⟩
      change inducedAct dL.weights (ch.wt kf) t (pk vk) = dL.weights.χ lam t • pk vk
      rw [← hpk_eq t vk]
      have hact : X_M.act t vk.val = dL.weights.χ lam t • vk.val := by
        rw [← X_M.act_rep]; exact (dL.weights.mem_eig _).mp hv_wt t ht
      have hs : (⟨X_M.act t vk.val, ch.stable kf.succ t vk.val vk.property⟩ : ch.stage kf.succ) =
          dL.weights.χ lam t • vk := Subtype.ext hact
      rw [hs, map_smul]
    have heq : lam = ch.wt kf := nabla_upper_eq_weight Bcell hpk_ne hpk_up hpk_wt
    subst heq
    exact ⟨hdom_k, pk ⟨v, hkf_succ.symm ▸ hv_k0⟩, hpk_ne⟩
  -- `dL.W X_M.rep m = ⊥` for all `m < 0`.
  have hWM_neg : ∀ {m : ℤ}, m < 0 → dL.W X_M.rep m = ⊥ := by
    intro m hm
    by_contra hne
    let sM := dL.split X_M.rep
    obtain ⟨lam, v, hv_W, hv_ne, hv_hi⟩ := sM.highest upM (sM.level_stable m) (m := m)
      (fun _ h => sM.bound h) hne
    have hle := dL.W_weight X_M.rep hv_W hv_hi.1 hv_ne
    obtain ⟨hdom, _⟩ := hdom_of_highest lam v hv_ne hv_hi
    have hnn : 0 ≤ dL.height lam := by
      rw [Data.height, twiceRho, pair_sum]
      exact Finset.sum_nonneg fun α hα => hdom α hα
    omega
  -- Fix a basis `B lam` of `H_K lam = K_sub ⊓ W_{h(lam)} ⊓ weight_lam` for every `lam : FL.P`.
  let H_K : FL.P → Submodule K C := fun lam =>
    K_sub ⊓ dL.W X_M.rep (dL.height lam) ⊓ dL.weight X_M.rep lam
  let I : FL.P → Type := fun lam => Module.Basis.ofVectorSpaceIndex K (H_K lam)
  let B : ∀ lam : FL.P, Module.Basis (I lam) K (H_K lam) := fun lam =>
    Module.Basis.ofVectorSpace K (H_K lam)
  -- For every `p : Σ lam, I lam`, `p.1` is dominant and `dL.nabla p.1` is nonzero.
  have hp_dom : ∀ p : Σ lam : FL.P, I lam, dL.Dominant p.1 ∧ ∃ f : dL.nabla p.1, f ≠ 0 := by
    intro ⟨lam, i⟩
    have hne : (B lam i).val ≠ 0 := fun h0 =>
      (B lam).ne_zero i (Subtype.ext h0)
    have hhi : dL.weights.Highest X_M.rep.onPoints lam (B lam i).val := by
      have h1 := (dL.split X_M.rep).proj_highest upM (B lam i).property.1.2 rfl
      rwa [(dL.split X_M.rep).proj_same (B lam i).property.2] at h1
    exact hdom_of_highest lam (B lam i).val hne hhi
  -- Extend each basis coordinate `(B lam).coord i` to a functional `ℓ lam i : C →ₗ[K] K`.
  have hℓ_ex : ∀ (lam : FL.P) (i : I lam), ∃ l : C →ₗ[K] K, ∀ v : H_K lam, l v.val = (B lam).coord i v :=
    fun lam i => exists_linearMap_extend (H_K lam) ((B lam).coord i)
  choose ℓ hℓ using hℓ_ex
  -- Define the `L`-equivariant coordinate hull map `Φ_raw p : C →ₗ[K] (L.Point K → K)` and
  -- its codomain-restricted version `Φ p : K_sub ⊓ dL.W X_M.rep (dL.height p.1) →ₗ[K] dL.nabla p.1`.
  let Φ_raw : (Σ lam : FL.P, I lam) → C →ₗ[K] (L.Point K → K) := fun p =>
    (dL.split X_M.rep).matrix (ℓ p.1 p.2) p.1
  have hΦ_apply : ∀ p x g, Φ_raw p x g = ℓ p.1 p.2 ((dL.split X_M.rep).proj p.1 (X_M.act g⁻¹ x)) :=
    fun p x g => by rw [Symbol.Weights.Split.matrix_apply, X_M.act_rep]
  have hΦ_act : ∀ p g x y, Φ_raw p (X_M.act g x) y = Φ_raw p x (g⁻¹ * y) := fun p g x y => by
    rw [hΦ_apply, hΦ_apply, mul_inv_rev, inv_inv, X_M.act_mul, AlgHom.comp_apply]
  have hΦ_mem : ∀ (p : Σ lam : FL.P, I lam) (x : C), x ∈ dL.W X_M.rep (dL.height p.1) →
      Φ_raw p x ∈ dL.nabla p.1 := by
    intro p x hx
    refine ⟨?_, fun g _ hu => (dL.split X_M.rep).matrix_lower downM (ℓ p.1 p.2) hx g hu,
      fun g _ ht => (dL.split X_M.rep).matrix_torus (ℓ p.1 p.2) p.1 x g ht⟩
    let f := (ℓ p.1 p.2).comp ((dL.split X_M.rep).proj p.1)
    refine ⟨L.σ (Representation.coeff X_M.rep f x), funext fun g => ?_⟩
    change g.eval (L.σ _) = _
    rw [← Point.inv_eval]
    exact Representation.coeff_eval X_M.rep f (L.pointDual g⁻¹) x
  have hΦ_prev : ∀ (p : Σ lam : FL.P, I lam) {m : ℤ} {x : C},
      dL.height p.1 = m → x ∈ dL.W X_M.rep (m - 1) → Φ_raw p x = 0 := by
    intro p m x hp hx
    funext g
    rw [hΦ_apply, ← X_M.act_rep, hx g⁻¹ p.1 (by change m - 1 < dL.height p.1; omega), map_zero]; rfl
  -- Kernel characterization of `{Φ_raw p | dL.height p.1 = m}` on `K_sub ⊓ dL.W X_M.rep m`.
  have hΦ_ker : ∀ (m : ℤ) (x : C), x ∈ K_sub → x ∈ dL.W X_M.rep m →
      (∀ p : Σ lam : FL.P, I lam, dL.height p.1 = m → Φ_raw p x = 0) →
      x ∈ dL.W X_M.rep (m - 1) := by
    intro m x hxK hxW hzero g lam hlam
    change m - 1 < dL.height lam at hlam
    by_cases hgt : m < dL.height lam
    · exact hxW g lam hgt
    · have hht : dL.height lam = m := by omega
      have hgx_K : X_M.act g x ∈ K_sub := hK_stab g x hxK
      have hgx_W : X_M.act g x ∈ dL.W X_M.rep m := dL.W_act X_M hxW g
      have hproj_K : (dL.split X_M.rep).proj lam (X_M.act g x) ∈ K_sub :=
        (dL.split X_M.rep).proj_mem (fun t _ y hy => by rw [X_M.act_rep]; exact hK_stab t y hy) hgx_K lam
      have hproj_W : (dL.split X_M.rep).proj lam (X_M.act g x) ∈ dL.W X_M.rep (dL.height lam) :=
        hht.symm ▸ dL.proj_W X_M hgx_W lam
      let v : H_K lam := ⟨(dL.split X_M.rep).proj lam (X_M.act g x),
        ⟨hproj_K, hproj_W⟩, (dL.split X_M.rep).weight_proj lam _⟩
      have hv0 : v = 0 := (B lam).repr.injective (Finsupp.ext fun i => by
        rw [map_zero, Finsupp.zero_apply]
        change (B lam).coord i v = 0
        rw [← hℓ lam i v]
        have h1 := congrFun (hzero ⟨lam, i⟩ hht) g⁻¹
        rw [hΦ_apply, inv_inv] at h1
        exact h1)
      rw [X_M.act_rep]
      exact congrArg Subtype.val hv0
  -- Pure-tensor lift expressed directly in terms of `Φ_raw`!
  have hΦ_lift : ∀ (p : Σ lam : FL.P, I lam) (f : dL.nabla p.1),
      ∃ x : C, x ∈ K_sub ∧ x ∈ dL.W X_M.rep (dL.height p.1) ∧
        Φ_raw p x = f.val ∧
        ∀ (q : Σ lam : FL.P, I lam), dL.height q.1 = dL.height p.1 → q ≠ p → Φ_raw q x = 0 := by
    intro ⟨lam, i⟩ f
    obtain ⟨x, hx_ker, hx_W, hx_proj⟩ := pure_tensor_lift_ker redL X_M X_N J uN hN res hres_act hres_upper
      lam (B lam i).val (B lam i).property.1.1 (B lam i).property.1.2 (B lam i).property.2 f
    refine ⟨x, hx_ker, hx_W, ?_, ?_⟩
    · funext g
      rw [hΦ_apply, hx_proj lam rfl g, ite_eq_left rfl, map_smul, hℓ lam i (B lam i)]
      change f.val g * (B lam).repr (B lam i) i = f.val g
      rw [Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    · rintro ⟨μ, j⟩ hμ hne
      funext g
      rw [hΦ_apply, hx_proj μ hμ g]
      by_cases hμlam : μ = lam
      · subst hμlam
        have hji : j ≠ i := fun h => hne (by subst h; rfl)
        rw [ite_eq_left rfl, map_smul, hℓ μ j (B μ i)]
        change f.val g * (B μ).repr (B μ i) j = 0
        rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hji, mul_zero]
      · rw [ite_eq_right hμlam, map_zero]; rfl
  -- Define `GoodLayered E`: `L`-stable, finite-dimensional, `≤ K_sub`, meeting every height
  -- layer in a finite subsum of `B`.
  let GoodLayered (E : Submodule K C) : Prop :=
    E ≤ K_sub ∧
    (∀ g : L.Point K, ∀ x ∈ E, X_M.act g x ∈ E) ∧
    Module.Finite K E ∧
    ∀ m : ℤ, ∃ S : Finset (Σ lam : FL.P, I lam),
      (∀ p ∈ S, dL.height p.1 = m) ∧
      (∀ x ∈ E, x ∈ dL.W X_M.rep m → ∀ p : Σ lam : FL.P, I lam,
        dL.height p.1 = m → p ∉ S → Φ_raw p x = 0) ∧
      (∀ p ∈ S, ∀ f : dL.nabla p.1, ∃ x ∈ E, x ∈ dL.W X_M.rep m ∧
        Φ_raw p x = f.val ∧
        ∀ q : Σ lam : FL.P, I lam, dL.height q.1 = m → q ≠ p → Φ_raw q x = 0)
  -- CHECK A: Every finite-dimensional `L`-stable `E₀ ≤ K_sub ⊓ W_{M-1}` lies inside a
  -- `GoodLayered` submodule `E ≤ K_sub ⊓ W_{M-1}`.
  have hex_goodLayered : ∀ (M_top : ℕ) (E₀ : Submodule K C),
      E₀ ≤ K_sub →
      (∀ g : L.Point K, ∀ x ∈ E₀, X_M.act g x ∈ E₀) →
      Module.Finite K E₀ →
      E₀ ≤ dL.W X_M.rep ((M_top : ℤ) - 1) →
      ∃ E : Submodule K C, E₀ ≤ E ∧ E ≤ dL.W X_M.rep ((M_top : ℤ) - 1) ∧ GoodLayered E := by
    intro M_top
    induction M_top with
    | zero =>
      intro E₀ _ _ _ hle_W
      have hbot : E₀ = ⊥ := le_bot_iff.mp (hle_W.trans (by rw [hWM_neg (by omega)]))
      refine ⟨⊥, hbot.le, bot_le, bot_le,
        fun g x hx => by rw [(Submodule.mem_bot K).mp hx, map_zero]; exact Submodule.zero_mem _,
        Module.Finite.bot K C, fun m => ⟨∅, fun p hp => (Finset.notMem_empty p hp).elim,
          fun x hx _ p _ _ => by rw [(Submodule.mem_bot K).mp hx, map_zero],
          fun p hp => (Finset.notMem_empty p hp).elim⟩⟩
    | succ M_top ih =>
      intro E₀ hE₀_K hE₀_stab hE₀_fin hE₀_W
      set m : ℤ := (M_top : ℤ)
      have hm_eq : (((M_top + 1 : ℕ) : ℤ) - 1) = m := by push_cast; ring
      rw [hm_eq] at hE₀_W ⊢
      -- 1. Collect the finite set `S_m` of basis indices `(lam, i)` of height `m` met by `E₀`.
      obtain ⟨G₀, hG₀⟩ := Module.Finite.fg_top (R := K) (M := E₀)
      let W_set : Finset FL.P := G₀.biUnion (fun e => (dL.split X_M.rep).support e.val)
      have hE₀_supp : ∀ x ∈ E₀, ∀ lam : FL.P, lam ∉ W_set → (dL.split X_M.rep).proj lam x = 0 := by
        intro x hx lam hlam
        have hmem : (⟨x, hx⟩ : E₀) ∈ Submodule.span K (G₀ : Set E₀) := by rw [hG₀]; trivial
        have haux : ∀ y : E₀, y ∈ Submodule.span K (G₀ : Set E₀) → (dL.split X_M.rep).proj lam y.val = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb => by change (dL.split X_M.rep).proj lam (a.val + b.val) = 0; rw [map_add, ha, hb, add_zero])
            (fun c a _ ha => by change (dL.split X_M.rep).proj lam (c • a.val) = 0; rw [map_smul, ha, smul_zero]) hy
          intro e he
          apply (dL.split X_M.rep).zero_outside
          intro hsupp
          exact hlam (Finset.mem_biUnion.mpr ⟨e, he, hsupp⟩)
        exact haux ⟨x, hx⟩ hmem
      have hfin_I : ∀ lam : FL.P, ∃ I_fin : Finset (I lam),
          ∀ v : H_K lam, v.val ∈ E₀ → ∀ i : I lam, i ∉ I_fin → (B lam).coord i v = 0 := by
        intro lam
        let Sub_lam : Submodule K (H_K lam) := E₀.comap (H_K lam).subtype
        have hfin_sub : Module.Finite K Sub_lam := by
          let f_emb : Sub_lam →ₗ[K] E₀ :=
            { toFun := fun v => ⟨v.val.val, v.property⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          exact Module.Finite.of_injective f_emb (fun a b h =>
            Subtype.ext (Subtype.ext (congrArg (Subtype.val : E₀ → C) h)))
        obtain ⟨G_lam, hG_lam⟩ := Module.Finite.fg_top (R := K) (M := Sub_lam)
        refine ⟨G_lam.biUnion (fun v => ((B lam).repr v.val).support), fun v hv i hi => ?_⟩
        have hmem : (⟨v, hv⟩ : Sub_lam) ∈ Submodule.span K (G_lam : Set Sub_lam) := by rw [hG_lam]; trivial
        have haux : ∀ y : Sub_lam, y ∈ Submodule.span K (G_lam : Set Sub_lam) → (B lam).coord i y.val = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb => by change (B lam).coord i (a.val + b.val) = 0; rw [map_add, ha, hb, add_zero])
            (fun c a _ ha => by change (B lam).coord i (c • a.val) = 0; rw [map_smul, ha, smul_zero]) hy
          intro e he
          change ((B lam).repr e.val) i = 0
          exact Finsupp.notMem_support_iff.mp fun hsupp => hi (Finset.mem_biUnion.mpr ⟨e, he, hsupp⟩)
        exact haux ⟨v, hv⟩ hmem
      choose I_fin hI_fin using hfin_I
      let S_m : Finset (Σ lam : FL.P, I lam) := (W_set.filter (fun lam => dL.height lam = m)).sigma I_fin
      have hSm_ht : ∀ p ∈ S_m, dL.height p.1 = m := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
      have hE₀_zero_out : ∀ x ∈ E₀, ∀ p : Σ lam : FL.P, I lam,
          dL.height p.1 = m → p ∉ S_m → Φ_raw p x = 0 := by
        intro x hx p hp_ht hp_not
        funext g
        rw [hΦ_apply]
        have hgx : X_M.act g⁻¹ x ∈ E₀ := hE₀_stab g⁻¹ x hx
        by_cases hpW : p.1 ∈ W_set
        · have hpI : p.2 ∉ I_fin p.1 := fun hI =>
            hp_not (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hpW, hp_ht⟩, hI⟩)
          have hproj_E₀ : (dL.split X_M.rep).proj p.1 (X_M.act g⁻¹ x) ∈ E₀ :=
            (dL.split X_M.rep).proj_mem (fun t _ y hy => by rw [X_M.act_rep]; exact hE₀_stab t y hy) hgx p.1
          let v : H_K p.1 := ⟨(dL.split X_M.rep).proj p.1 (X_M.act g⁻¹ x),
            ⟨hE₀_K hproj_E₀, hp_ht.symm ▸ hE₀_W hproj_E₀⟩, (dL.split X_M.rep).weight_proj p.1 _⟩
          change ℓ p.1 p.2 v.val = 0
          rw [hℓ p.1 p.2 v]
          exact hI_fin p.1 v hproj_E₀ p.2 hpI
        · rw [hE₀_supp (X_M.act g⁻¹ x) hgx p.1 hpW, map_zero]; rfl
      -- 2. For each `p ∈ S_m`, lift a finite spanning set `T_p` of `dL.nabla p.1`.
      have hspan_nabla : ∀ p : Σ lam : FL.P, I lam,
          ∃ T_p : Finset (dL.nabla p.1), Submodule.span K (T_p : Set (dL.nabla p.1)) = ⊤ := fun p =>
        let _ := dL.nabla_any_finite redL p.1
        Module.Finite.fg_top
      choose T_p hT_p using hspan_nabla
      have hlift_p : ∀ (p : Σ lam : FL.P, I lam) (f : dL.nabla p.1),
          ∃ x : C, x ∈ K_sub ∧ x ∈ dL.W X_M.rep (dL.height p.1) ∧
            Φ_raw p x = f.val ∧
            ∀ (q : Σ lam : FL.P, I lam), dL.height q.1 = dL.height p.1 → q ≠ p → Φ_raw q x = 0 :=
        hΦ_lift
      choose xl hxl_K hxl_W hxl_eq hxl_other using hlift_p
      -- Orbit spans `orb p f` of `xl p f`.
      let orb : ∀ (p : Σ lam : FL.P, I lam), dL.nabla p.1 → Submodule K C := fun p f =>
        Submodule.span K (Set.range (fun g : L.Point K => X_M.rep.onPoints g (xl p f)))
      let E_1 : Submodule K C := E₀ ⊔ S_m.sup (fun p => (T_p p).sup (fun f => orb p f))
      have hE₀_le_E₁ : E₀ ≤ E_1 := le_sup_left
      have horb_le_E₁ : ∀ p ∈ S_m, ∀ f ∈ T_p p, orb p f ≤ E_1 := fun p hp f hf =>
        (Finset.le_sup (f := fun f => orb p f) hf).trans
          ((Finset.le_sup (f := fun p => (T_p p).sup (fun f => orb p f)) hp).trans le_sup_right)
      have horb_props : ∀ p ∈ S_m, ∀ f : dL.nabla p.1,
          xl p f ∈ orb p f ∧
          orb p f ≤ K_sub ∧
          orb p f ≤ dL.W X_M.rep m ∧
          (∀ g : L.Point K, ∀ x ∈ orb p f, X_M.act g x ∈ orb p f) ∧
          Module.Finite K (orb p f) ∧
          (∀ q : Σ lam : FL.P, I lam, dL.height q.1 = m → q ≠ p → ∀ x ∈ orb p f, Φ_raw q x = 0) := by
        intro p hp f
        obtain ⟨hmem, hstab, hfin⟩ := local_finite_orbit_span X_M.rep (xl p f)
        have hht_p : dL.height p.1 = m := hSm_ht p hp
        refine ⟨hmem, ?_, ?_, fun g x hx => by rw [← X_M.act_rep]; exact hstab g x hx, hfin, ?_⟩
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨g, rfl⟩; dsimp only; rw [X_M.act_rep]; exact hK_stab g _ (hxl_K p f)
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨g, rfl⟩; dsimp only; rw [X_M.act_rep]; exact dL.W_act X_M (hht_p ▸ hxl_W p f) g
        · intro q hq hqp x hx
          refine Submodule.span_induction ?_ (map_zero _)
            (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
            (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hx
          rintro _ ⟨g, rfl⟩
          funext y
          dsimp only; rw [X_M.act_rep, hΦ_act, hxl_other p f q (hq.trans hht_p.symm) hqp]; rfl
      have hE₁_K : E_1 ≤ K_sub :=
        sup_le hE₀_K (Finset.sup_le fun p hp => Finset.sup_le fun f _ => (horb_props p hp f).2.1)
      have hE₁_W : E_1 ≤ dL.W X_M.rep m :=
        sup_le hE₀_W (Finset.sup_le fun p hp => Finset.sup_le fun f _ => (horb_props p hp f).2.2.1)
      have hE₁_stab : ∀ g : L.Point K, ∀ x ∈ E_1, X_M.act g x ∈ E_1 := by
        intro g x hx
        have hsup_stab : ∀ (T : Finset (Σ lam : FL.P, I lam))
            (hT : ∀ p ∈ T, p ∈ S_m),
            ∀ y ∈ T.sup (fun p => (T_p p).sup (fun f => orb p f)),
              X_M.act g y ∈ T.sup (fun p => (T_p p).sup (fun f => orb p f)) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            intro _ y hy; rw [Finset.sup_empty] at hy ⊢
            rw [(Submodule.mem_bot K).mp hy, map_zero]; exact Submodule.zero_mem _
          | @insert p T hpT ihT =>
            intro hT y hy
            rw [Finset.sup_insert, Submodule.mem_sup] at hy ⊢
            obtain ⟨a, ha, b, hb, rfl⟩ := hy
            have hpS : p ∈ S_m := hT p (Finset.mem_insert_self _ _)
            have ha' : X_M.act g a ∈ (T_p p).sup (fun f => orb p f) := by
              have hinner : ∀ (U : Finset (dL.nabla p.1)),
                  ∀ z ∈ U.sup (fun f => orb p f), X_M.act g z ∈ U.sup (fun f => orb p f) := by
                intro U
                induction U using Finset.induction_on with
                | empty =>
                  intro z hz; rw [Finset.sup_empty] at hz ⊢
                  rw [(Submodule.mem_bot K).mp hz, map_zero]; exact Submodule.zero_mem _
                | @insert f U hfU ihU =>
                  intro z hz
                  rw [Finset.sup_insert, Submodule.mem_sup] at hz ⊢
                  obtain ⟨u, hu, v, hv, rfl⟩ := hz
                  exact ⟨X_M.act g u, (horb_props p hpS f).2.2.2.1 g u hu,
                    X_M.act g v, ihU v hv, (map_add _ _ _).symm⟩
              exact hinner (T_p p) a ha
            exact ⟨X_M.act g a, ha', X_M.act g b, ihT (fun q hq => hT q (Finset.mem_insert_of_mem hq)) b hb,
              (map_add _ _ _).symm⟩
        rw [Submodule.mem_sup] at hx ⊢
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        exact ⟨X_M.act g a, hE₀_stab g a ha, X_M.act g b, hsup_stab S_m (fun _ h => h) b hb,
          (map_add _ _ _).symm⟩
      have hE₁_fin : Module.Finite K E_1 := by
        have hfin_sup : ∀ {ι : Type} (s : Finset ι) (F : ι → Submodule K C),
            (∀ i ∈ s, Module.Finite K (F i)) → Module.Finite K ↥(s.sup F) := by
          intro ι s F hF
          induction s using Finset.induction_on with
          | empty => rw [Finset.sup_empty]; exact Module.Finite.bot K C
          | @insert i s his ihs =>
            rw [Finset.sup_insert]
            let _ := hF i (Finset.mem_insert_self _ _)
            let _ := ihs (fun j hj => hF j (Finset.mem_insert_of_mem hj))
            exact finite_sup (F i) (s.sup F)
        have hfin2 : Module.Finite K ↥(S_m.sup (fun p => (T_p p).sup (fun f => orb p f))) :=
          hfin_sup S_m _ (fun p hp => hfin_sup (T_p p) _ (fun f _ => (horb_props p hp f).2.2.2.2.1))
        exact finite_sup E₀ _
      have hE₁_zero_out : ∀ x ∈ E_1, ∀ q : Σ lam : FL.P, I lam,
          dL.height q.1 = m → q ∉ S_m → Φ_raw q x = 0 := by
        intro x hx q hq hq_not
        have hle_ker : E_1 ≤ LinearMap.ker (Φ_raw q) := by
          refine sup_le (fun y hy => LinearMap.mem_ker.mpr (hE₀_zero_out y hy q hq hq_not)) ?_
          refine Finset.sup_le fun p hp => Finset.sup_le fun f _ => fun y hy => ?_
          exact LinearMap.mem_ker.mpr ((horb_props p hp f).2.2.2.2.2 q hq (fun h => hq_not (h ▸ hp)) y hy)
        exact LinearMap.mem_ker.mp (hle_ker hx)
      have hE₁_hit : ∀ p ∈ S_m, ∀ f : dL.nabla p.1, ∃ x ∈ E_1, x ∈ dL.W X_M.rep m ∧
          Φ_raw p x = f.val ∧
          ∀ q : Σ lam : FL.P, I lam, dL.height q.1 = m → q ≠ p → Φ_raw q x = 0 := by
        intro p hp f
        have hmem : f ∈ Submodule.span K (T_p p : Set (dL.nabla p.1)) := by rw [hT_p p]; trivial
        refine Submodule.span_induction ?_
          ⟨0, E_1.zero_mem, Submodule.zero_mem _, map_zero _, fun _ _ _ => map_zero _⟩
          (fun f₁ f₂ _ _ ⟨x₁, hx₁E, hx₁W, hx₁p, hx₁o⟩ ⟨x₂, hx₂E, hx₂W, hx₂p, hx₂o⟩ =>
            ⟨x₁ + x₂, E_1.add_mem hx₁E hx₂E, Submodule.add_mem _ hx₁W hx₂W,
              by rw [map_add, hx₁p, hx₂p]; rfl,
              fun q hq hqp => by rw [map_add, hx₁o q hq hqp, hx₂o q hq hqp, add_zero]⟩)
          (fun c f₁ _ ⟨x₁, hx₁E, hx₁W, hx₁p, hx₁o⟩ =>
            ⟨c • x₁, E_1.smul_mem c hx₁E, Submodule.smul_mem _ c hx₁W,
              by rw [map_smul, hx₁p]; rfl,
              fun q hq hqp => by rw [map_smul, hx₁o q hq hqp, smul_zero]⟩) hmem
        intro f₀ hf₀
        have hht_p : dL.height p.1 = m := hSm_ht p hp
        exact ⟨xl p f₀, horb_le_E₁ p hp f₀ hf₀ (horb_props p hp f₀).1, hht_p ▸ hxl_W p f₀,
          hxl_eq p f₀, fun q hq hqp => hxl_other p f₀ q (hq.trans hht_p.symm) hqp⟩
      -- 3. Apply the induction hypothesis to `E'_0 := E_1 ⊓ dL.W X_M.rep (m - 1)`.
      let E'_0 : Submodule K C := E_1 ⊓ dL.W X_M.rep (m - 1)
      have hE'₀_K : E'_0 ≤ K_sub := inf_le_left.trans hE₁_K
      have hE'₀_stab : ∀ g : L.Point K, ∀ x ∈ E'_0, X_M.act g x ∈ E'_0 := fun g x hx =>
        ⟨hE₁_stab g x hx.1, dL.W_act X_M hx.2 g⟩
      have hE'₀_fin : Module.Finite K E'_0 :=
        Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
      obtain ⟨E_2, hE'₀_le_E₂, hE₂_Wprev, hE₂_K, hE₂_stab, hE₂_fin, hE₂_layers⟩ :=
        ih E'_0 hE'₀_K hE'₀_stab hE'₀_fin inf_le_right
      -- 4. Set `E := E_1 ⊔ E_2` and verify all properties!
      let E : Submodule K C := E_1 ⊔ E_2
      have hE_W : E ≤ dL.W X_M.rep m := sup_le hE₁_W (hE₂_Wprev.trans (dL.W_mono X_M.rep (by omega)))
      have hE_K : E ≤ K_sub := sup_le hE₁_K hE₂_K
      have hE_stab : ∀ g : L.Point K, ∀ x ∈ E, X_M.act g x ∈ E := fun g x hx => by
        rw [Submodule.mem_sup] at hx ⊢
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        exact ⟨X_M.act g a, hE₁_stab g a ha, X_M.act g b, hE₂_stab g b hb, (map_add _ _ _).symm⟩
      have hE_fin : Module.Finite K E := finite_sup E_1 E_2
      refine ⟨E, hE₀_le_E₁.trans le_sup_left, hE_W, hE_K, hE_stab, hE_fin, fun k => ?_⟩
      rcases lt_trichotomy k m with hlt | rfl | hgt
      · -- `k < m`: `E ⊓ W_k = E_2 ⊓ W_k`!
        obtain ⟨S_k, hSk_ht, hSk_zero, hSk_hit⟩ := hE₂_layers k
        have hEq_k : ∀ x : C, x ∈ E → x ∈ dL.W X_M.rep k → x ∈ E_2 := by
          intro x hxE hxk
          rw [Submodule.mem_sup] at hxE
          obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := hxE
          have hW_prev : e₁ + e₂ ∈ dL.W X_M.rep (m - 1) := dL.W_mono X_M.rep (by omega) hxk
          have he₁_prev : e₁ ∈ E'_0 := ⟨he₁, by
            have := Submodule.sub_mem (dL.W X_M.rep (m - 1)) hW_prev (hE₂_Wprev he₂)
            rwa [add_sub_cancel_right] at this⟩
          exact E_2.add_mem (hE'₀_le_E₂ he₁_prev) he₂
        exact ⟨S_k, hSk_ht,
          fun x hxE hxk p hp hpn => hSk_zero x (hEq_k x hxE hxk) hxk p hp hpn,
          fun p hp f => let ⟨x, hx₂, hxk, hpx, hox⟩ := hSk_hit p hp f
            ⟨x, Submodule.mem_sup_right hx₂, hxk, hpx, hox⟩⟩
      · -- `k = m`: `Φ_raw` at height `m` vanishes on `E_2 ≤ W_{m-1}`!
        refine ⟨S_m, hSm_ht, fun x hxE _ p hp hpn => ?_,
          fun p hp f => let ⟨x, hx₁, hxm, hpx, hox⟩ := hE₁_hit p hp f
            ⟨x, Submodule.mem_sup_left hx₁, hxm, hpx, hox⟩⟩
        rw [Submodule.mem_sup] at hxE
        obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := hxE
        rw [map_add, hE₁_zero_out e₁ he₁ p hp hpn, hΦ_prev p hp (hE₂_Wprev he₂), add_zero]
      · -- `k > m`: `E ≤ W_m ≤ W_{k-1}`, so `Φ_raw` vanishes at height `k`!
        refine ⟨∅, fun p hp => (Finset.notMem_empty p hp).elim, fun x hxE _ p hp _ => ?_,
          fun p hp => (Finset.notMem_empty p hp).elim⟩
        exact hΦ_prev p hp (dL.W_mono X_M.rep (by omega) (hE_W hxE))
  -- CHECK B: Any two nested `GoodLayered` submodules `E ≤ E'` connect via `Chain (GoodStepSub ...)`.
  have hchain_goodLayered : ∀ (E E' : Submodule K C),
      E ≤ E' → GoodLayered E → GoodLayered E' →
      Chain (GoodStepSub dL X_M.rep K_sub) E E' := by
    intro E E' hEE' ⟨hEK, hEstab, _, hElayers⟩ ⟨hE'K, hE'stab, hE'fin, hE'layers⟩
    -- Find `M_top : ℕ` with `E' ≤ dL.W X_M.rep (M_top - 1)`.
    obtain ⟨G', hG'⟩ := Module.Finite.fg_top (R := K) (M := E')
    have hG'_W : ∀ e : G', ∃ m : ℤ, e.val.val ∈ dL.W X_M.rep m := fun e =>
      dL.W_exhaustive X_M.rep e.val.val
    choose fm hfm using hG'_W
    let M_nat : ℕ := G'.attach.sup (fun e => (fm e).toNat)
    let M_top : ℕ := M_nat + 1
    have hE'_Wtop : E' ≤ dL.W X_M.rep ((M_top : ℤ) - 1) := by
      intro x hx
      have hmem : (⟨x, hx⟩ : E') ∈ Submodule.span K (G' : Set E') := by rw [hG']; trivial
      have haux : ∀ y : E', y ∈ Submodule.span K (G' : Set E') →
          y.val ∈ dL.W X_M.rep ((M_top : ℤ) - 1) := by
        intro y hy
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun c a _ ha => Submodule.smul_mem _ c ha) hy
        intro e he
        have hle_M : fm ⟨e, he⟩ ≤ (M_top : ℤ) - 1 := by
          have h1 : (fm ⟨e, he⟩).toNat ≤ M_nat :=
            Finset.le_sup (f := fun e : G' => (fm e).toNat) (Finset.mem_attach G' ⟨e, he⟩)
          dsimp only [M_top]; omega
        exact dL.W_mono X_M.rep hle_M (hfm ⟨e, he⟩)
      exact haux ⟨x, hx⟩ hmem
    -- Intermediate height stages `F_n := E ⊔ (E' ⊓ W_{n-1})`.
    let F_stage : ℕ → Submodule K C := fun n => E ⊔ (E' ⊓ dL.W X_M.rep ((n : ℤ) - 1))
    have hF0 : F_stage 0 = E := by
      dsimp only [F_stage]; rw [hWM_neg (by omega), inf_bot_eq, sup_bot_eq]
    have hFtop : F_stage M_top = E' := by
      dsimp only [F_stage]; rw [inf_eq_left.mpr hE'_Wtop, sup_eq_right.mpr hEE']
    -- Step from `F_stage n` to `F_stage (n + 1)` via Finset induction over `S'_m \ S_m`.
    have hFstep : ∀ n : ℕ, Chain (GoodStepSub dL X_M.rep K_sub) (F_stage n) (F_stage (n + 1)) := by
      intro n
      set m : ℤ := (n : ℤ)
      have hm_eq : (((n + 1 : ℕ) : ℤ) - 1) = m := by push_cast; ring
      obtain ⟨S_m, hSm_ht, hSm_zero, hSm_hit⟩ := hElayers m
      obtain ⟨S'_m, hS'm_ht, hS'm_zero, hS'm_hit⟩ := hE'layers m
      have hS_sub : S_m ⊆ S'_m := by
        intro p hp
        obtain ⟨_, f₀, hf₀_ne⟩ := hp_dom p
        obtain ⟨x, hxE, hxW, hpx, _⟩ := hSm_hit p hp f₀
        by_contra hnot
        have h0 := hS'm_zero x (hEE' hxE) hxW p (hSm_ht p hp) hnot
        rw [hpx] at h0
        exact hf₀_ne (Subtype.ext h0)
      -- For `T : Finset` with `S_m ⊆ T ⊆ S'_m`, define `Q T` and `P T = E ⊔ Q T`.
      let Q : Finset (Σ lam : FL.P, I lam) → Submodule K C := fun T =>
        { carrier := {x | x ∈ E' ∧ x ∈ dL.W X_M.rep m ∧
            ∀ p : Σ lam : FL.P, I lam, dL.height p.1 = m → p ∉ T → Φ_raw p x = 0}
          zero_mem' := ⟨E'.zero_mem, Submodule.zero_mem _, fun _ _ _ => map_zero _⟩
          add_mem' := fun hx hy => ⟨E'.add_mem hx.1 hy.1, Submodule.add_mem _ hx.2.1 hy.2.1,
            fun p hp hpn => by rw [map_add, hx.2.2 p hp hpn, hy.2.2 p hp hpn, add_zero]⟩
          smul_mem' := fun c x hx => ⟨E'.smul_mem c hx.1, Submodule.smul_mem _ c hx.2.1,
            fun p hp hpn => by rw [map_smul, hx.2.2 p hp hpn, smul_zero]⟩ }
      let P : Finset (Σ lam : FL.P, I lam) → Submodule K C := fun T => E ⊔ Q T
      have hQ_stab : ∀ T (g : L.Point K), ∀ x ∈ Q T, X_M.act g x ∈ Q T := fun T g x hx =>
        ⟨hE'stab g x hx.1, dL.W_act X_M hx.2.1 g, fun p hp hpn => funext fun y => by
          rw [hΦ_act, hx.2.2 p hp hpn]; rfl⟩
      have hP_stab : ∀ T (g : L.Point K), ∀ x ∈ P T, X_M.rep.onPoints g x ∈ P T := fun T g x hx => by
        rw [X_M.act_rep]
        rw [Submodule.mem_sup] at hx ⊢
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        exact ⟨X_M.act g a, hEstab g a ha, X_M.act g b, hQ_stab T g b hb, (map_add _ _ _).symm⟩
      have hP_K : ∀ T, P T ≤ K_sub := fun T => sup_le hEK (fun x hx => hE'K hx.1)
      have hP_start : P S_m = F_stage n := by
        apply le_antisymm
        · refine sup_le le_sup_left fun x hx => ?_
          have hlift_each : ∀ p : Σ lam : FL.P, I lam,
              ∃ e : C, e ∈ E ∧ e ∈ dL.W X_M.rep m ∧
                (p ∈ S_m → Φ_raw p e = Φ_raw p x ∧
                  ∀ q : Σ lam : FL.P, I lam, dL.height q.1 = m → q ≠ p → Φ_raw q e = 0) := by
            intro p
            by_cases hp : p ∈ S_m
            · have hht_p : dL.height p.1 = m := hSm_ht p hp
              let fx : dL.nabla p.1 := ⟨Φ_raw p x, hΦ_mem p x (hht_p.symm ▸ hx.2.1)⟩
              obtain ⟨e, heE, heW, hpe, hoe⟩ := hSm_hit p hp fx
              exact ⟨e, heE, heW, fun _ => ⟨hpe, hoe⟩⟩
            · exact ⟨0, E.zero_mem, Submodule.zero_mem _, fun h => (hp h).elim⟩
          choose ep hep_E hep_W hep_spec using hlift_each
          let e_sum : C := ∑ p ∈ S_m, ep p
          have he_E : e_sum ∈ E := E.sum_mem fun p _ => hep_E p
          have he_W : e_sum ∈ dL.W X_M.rep m := Submodule.sum_mem _ fun p _ => hep_W p
          have hdiff_Wprev : x - e_sum ∈ dL.W X_M.rep (m - 1) := by
            apply hΦ_ker m (x - e_sum) (K_sub.sub_mem (hE'K hx.1) (hEK he_E))
              (Submodule.sub_mem _ hx.2.1 he_W)
            intro q hq
            rw [map_sub, sub_eq_zero]
            by_cases hqS : q ∈ S_m
            · rw [map_sum, Finset.sum_eq_single q]
              · exact (hep_spec q hqS).1.symm
              · intro p hp hne; exact (hep_spec p hp).2 q hq hne.symm
              · intro hnot; exact (hnot hqS).elim
            · rw [hx.2.2 q hq hqS, hSm_zero e_sum he_E he_W q hq hqS]
          rw [Submodule.mem_sup]
          exact ⟨e_sum, he_E, x - e_sum, ⟨E'.sub_mem hx.1 (hEE' he_E), hdiff_Wprev⟩, add_sub_cancel e_sum x⟩
        · refine sup_le le_sup_left fun x hx => Submodule.mem_sup_right ?_
          exact ⟨hx.1, dL.W_mono X_M.rep (by omega) hx.2, fun p hp _ => hΦ_prev p hp hx.2⟩
      have hP_end : P S'_m = F_stage (n + 1) := by
        dsimp only [F_stage, P]; rw [hm_eq]
        congr 1
        ext x
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hS'm_zero x h.1 h.2⟩⟩
      -- Single step `P (S_m ∪ T) → P (S_m ∪ insert p T)` for `p ∈ S'_m \ (S_m ∪ T)`.
      have hP_step : ∀ (T : Finset (Σ lam : FL.P, I lam)) (p : Σ lam : FL.P, I lam),
          S_m ⊆ T → T ⊆ S'_m → p ∈ S'_m → p ∉ T →
          GoodStepSub dL X_M.rep K_sub (P T) (P (insert p T)) := by
        intro T p hST hTS' hpS' hpT
        have hp_notS : p ∉ S_m := fun h => hpT (hST h)
        have hp_ht : dL.height p.1 = m := hS'm_ht p hpS'
        have hle_P : P T ≤ P (insert p T) :=
          sup_le_sup_left (fun x hx => ⟨hx.1, hx.2.1, fun q hq hqn =>
            hx.2.2 q hq (fun h => hqn (Finset.mem_insert_of_mem h))⟩) E
        -- Well-defined `L`-equivariant map `Ψ : P (insert p T) →ₗ[K] dL.nabla p.1`.
        have hdecomp : ∀ x : P (insert p T), ∃ a b : C, a ∈ E ∧ b ∈ Q (insert p T) ∧ a + b = x.val := by
          intro x
          obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.property
          exact ⟨a, b, ha, hb, hab⟩
        choose da db hda hdb hdab using hdecomp
        have hwd : ∀ (a₁ b₁ a₂ b₂ : C), a₁ ∈ E → b₁ ∈ Q (insert p T) →
            a₂ ∈ E → b₂ ∈ Q (insert p T) → a₁ + b₁ = a₂ + b₂ → Φ_raw p b₁ = Φ_raw p b₂ := by
          intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ heq
          have hdiff : b₁ - b₂ = a₂ - a₁ := by
            rw [sub_eq_sub_iff_add_eq_add, add_comm b₁ a₁]
            exact heq
          have hmemE : b₁ - b₂ ∈ E := hdiff ▸ E.sub_mem ha₂ ha₁
          have hmemW : b₁ - b₂ ∈ dL.W X_M.rep m := Submodule.sub_mem _ hb₁.2.1 hb₂.2.1
          have h0 : Φ_raw p (b₁ - b₂) = 0 := hSm_zero (b₁ - b₂) hmemE hmemW p hp_ht hp_notS
          rw [map_sub, sub_eq_zero] at h0
          exact h0
        let Ψ : P (insert p T) →ₗ[K] dL.nabla p.1 :=
          { toFun := fun x => ⟨Φ_raw p (db x), hΦ_mem p (db x) (hp_ht.symm ▸ (hdb x).2.1)⟩
            map_add' := fun x y => Subtype.ext (by
              change Φ_raw p (db (x + y)) = Φ_raw p (db x) + Φ_raw p (db y)
              rw [← map_add]
              exact hwd (da (x + y)) (db (x + y)) (da x + da y) (db x + db y)
                (hda _) (hdb _) (E.add_mem (hda x) (hda y)) ((Q _).add_mem (hdb x) (hdb y))
                (by rw [hdab (x + y)]; change x.val + y.val = _; rw [← hdab x, ← hdab y]; abel))
            map_smul' := fun c x => Subtype.ext (by
              change Φ_raw p (db (c • x)) = c • Φ_raw p (db x)
              rw [← map_smul]
              exact hwd (da (c • x)) (db (c • x)) (c • da x) (c • db x)
                (hda _) (hdb _) (E.smul_mem c (hda x)) ((Q _).smul_mem c (hdb x))
                (by rw [hdab (c • x)]; change c • x.val = _; rw [← hdab x, smul_add])) }
        have hΨ_eval : ∀ (x : P (insert p T)) (a b : C), a ∈ E → b ∈ Q (insert p T) →
            a + b = x.val → (Ψ x).val = Φ_raw p b := fun x a b ha hb hab =>
          hwd (da x) (db x) a b (hda x) (hdb x) ha hb ((hdab x).trans hab.symm)
        refine ⟨hle_P, hP_K _, hP_stab _, Or.inr ⟨p.1, (hp_dom p).1, Ψ, ?_, ?_, ?_⟩⟩
        · -- Surjectivity of `Ψ`
          intro f
          obtain ⟨x, hxE', hxW, hpx, hox⟩ := hS'm_hit p hpS' f
          have hxQ : x ∈ Q (insert p T) := ⟨hxE', hxW, fun q hq hqn =>
            hox q hq (fun h => hqn (h ▸ Finset.mem_insert_self p T))⟩
          refine ⟨⟨x, Submodule.mem_sup_right hxQ⟩, Subtype.ext ?_⟩
          rw [hΨ_eval ⟨x, Submodule.mem_sup_right hxQ⟩ 0 x E.zero_mem hxQ (zero_add x), hpx]
        · -- Kernel of `Ψ` equals `P T`
          intro x
          constructor
          · intro h0
            have hΦ0 : Φ_raw p (db x) = 0 := congrArg Subtype.val h0
            have hdb_T : db x ∈ Q T := ⟨(hdb x).1, (hdb x).2.1, fun q hq hqn => by
              by_cases hqp : q = p
              · subst hqp; exact hΦ0
              · exact (hdb x).2.2 q hq (by simp [hqp, hqn])⟩
            rw [← hdab x]
            exact Submodule.mem_sup.mpr ⟨da x, hda x, db x, hdb_T, rfl⟩
          · intro hxT
            rw [Submodule.mem_sup] at hxT
            obtain ⟨a, ha, b, hb, hab⟩ := hxT
            have hb_ins : b ∈ Q (insert p T) := ⟨hb.1, hb.2.1, fun q hq hqn =>
              hb.2.2 q hq (fun h => hqn (Finset.mem_insert_of_mem h))⟩
            apply Subtype.ext
            rw [hΨ_eval x a b ha hb_ins hab, hb.2.2 p hp_ht hpT]; rfl
        · -- `L`-equivariance of `Ψ`
          intro g x
          apply Subtype.ext; funext y
          have hgx : X_M.act g (da x) + X_M.act g (db x) = X_M.rep.onPoints g x.val := by
            rw [← map_add, hdab x, X_M.act_rep]
          rw [hΨ_eval _ (X_M.act g (da x)) (X_M.act g (db x)) (hEstab g _ (hda x))
            (hQ_stab _ g _ (hdb x)) hgx, hΦ_act]
          rfl
      -- Induct on `U ⊆ S'_m \ S_m` to build the chain from `P S_m` to `P (S_m ∪ U)`.
      have hsub_chain : ∀ (U : Finset (Σ lam : FL.P, I lam)), U ⊆ S'_m →
          Chain (GoodStepSub dL X_M.rep K_sub) (P S_m) (P (S_m ∪ U)) := by
        intro U
        induction U using Finset.induction_on with
        | empty => intro _; rw [Finset.union_empty]; exact Chain.refl _
        | @insert p U hpU ihU =>
          intro hU
          have hpS' : p ∈ S'_m := hU (Finset.mem_insert_self _ _)
          have hU' : U ⊆ S'_m := fun q hq => hU (Finset.mem_insert_of_mem hq)
          have hch := ihU hU'
          by_cases hpSm : p ∈ S_m
          · have heq : S_m ∪ insert p U = S_m ∪ U := by
              ext q; simp only [Finset.mem_union, Finset.mem_insert]
              exact ⟨fun h => by rcases h with h | rfl | h; exact Or.inl h; exact Or.inl hpSm; exact Or.inr h,
                fun h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
            rwa [heq]
          · have heq : S_m ∪ insert p U = insert p (S_m ∪ U) := by
              ext q; simp only [Finset.mem_union, Finset.mem_insert]; tauto
            rw [heq]
            exact hch.snoc (hP_step (S_m ∪ U) p Finset.subset_union_left
              (Finset.union_subset hS_sub hU') hpS' (by simp [hpSm, hpU]))
      have hfull := hsub_chain S'_m Finset.Subset.rfl
      rw [Finset.union_eq_right.mpr hS_sub, hP_start, hP_end] at hfull
      exact hfull
    -- Concatenate `F_stage 0 → F_stage 1 → ... → F_stage M_top`.
    have hconcat : ∀ k : ℕ, Chain (GoodStepSub dL X_M.rep K_sub) (F_stage 0) (F_stage k) := by
      intro k
      induction k with
      | zero => exact Chain.refl _
      | succ k ihk => exact chain_trans ihk (hFstep k)
    simpa only [hF0, hFtop] using hconcat M_top
  -- Build a recursive nested sequence `seq : ℕ → { E : Submodule K C // GoodLayered E }`
  -- starting at `⊥` with `K_sub ⊓ J.stage n ≤ seq (n + 1)`!
  have hbot_good : GoodLayered ⊥ :=
    ⟨bot_le, fun _ x hx => by rw [(Submodule.mem_bot K).mp hx, map_zero]; exact Submodule.zero_mem _,
      Module.Finite.bot K C, fun _ => ⟨∅, fun _ hp => (Finset.notMem_empty _ hp).elim,
        fun x hx _ _ _ _ => by rw [(Submodule.mem_bot K).mp hx, map_zero],
        fun _ hp => (Finset.notMem_empty _ hp).elim⟩⟩
  have hstep_seq : ∀ (n : ℕ) (E : { S : Submodule K C // GoodLayered S }),
      ∃ E' : { S : Submodule K C // GoodLayered S }, E.val ⊔ (K_sub ⊓ J.stage n) ≤ E'.val := by
    intro n ⟨E, hEK, hEstab, hEfin, hElayers⟩
    let E₀ : Submodule K C := E ⊔ (K_sub ⊓ J.stage n)
    have hE₀_K : E₀ ≤ K_sub := sup_le hEK inf_le_left
    have hE₀_stab : ∀ g : L.Point K, ∀ x ∈ E₀, X_M.act g x ∈ E₀ := fun g x hx => by
      rw [Submodule.mem_sup] at hx ⊢
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact ⟨X_M.act g a, hEstab g a ha, X_M.act g b, ⟨hK_stab g b hb.1, J.stable n g b hb.2⟩,
        (map_add _ _ _).symm⟩
    have hJfin : Module.Finite K (J.stage n) := J.finite redL n
    have hKJfin : Module.Finite K ↥(K_sub ⊓ J.stage n) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective _)
    have hE₀_fin : Module.Finite K E₀ := finite_sup E (K_sub ⊓ J.stage n)
    -- Bound `E₀` in `dL.W X_M.rep (M_top - 1)`.
    obtain ⟨G₀, hG₀⟩ := Module.Finite.fg_top (R := K) (M := E₀)
    choose fm hfm using fun e : G₀ => dL.W_exhaustive X_M.rep e.val.val
    let M_nat : ℕ := G₀.attach.sup (fun e => (fm e).toNat)
    let M_top : ℕ := M_nat + 1
    have hE₀_W : E₀ ≤ dL.W X_M.rep ((M_top : ℤ) - 1) := by
      intro x hx
      have hmem : (⟨x, hx⟩ : E₀) ∈ Submodule.span K (G₀ : Set E₀) := by rw [hG₀]; trivial
      have haux : ∀ y : E₀, y ∈ Submodule.span K (G₀ : Set E₀) →
          y.val ∈ dL.W X_M.rep ((M_top : ℤ) - 1) := by
        intro y hy
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun c a _ ha => Submodule.smul_mem _ c ha) hy
        intro e he
        have h1 : (fm ⟨e, he⟩).toNat ≤ M_nat :=
          Finset.le_sup (f := fun e : G₀ => (fm e).toNat) (Finset.mem_attach G₀ ⟨e, he⟩)
        exact dL.W_mono X_M.rep (by dsimp only [M_top]; omega) (hfm ⟨e, he⟩)
      exact haux ⟨x, hx⟩ hmem
    obtain ⟨E', hE₀_le, _, hE'_good⟩ := hex_goodLayered M_top E₀ hE₀_K hE₀_stab hE₀_fin hE₀_W
    exact ⟨⟨E', hE'_good⟩, hE₀_le⟩
  let seq : ℕ → { S : Submodule K C // GoodLayered S } :=
    Nat.rec ⟨⊥, hbot_good⟩ (fun n prev => (hstep_seq n prev).choose)
  have hseq0 : (seq 0).val = ⊥ := rfl
  have hseq_mono : ∀ n, (seq n).val ≤ (seq (n + 1)).val := fun n =>
    le_sup_left.trans (hstep_seq n (seq n)).choose_spec
  have hseq_stage : ∀ n, K_sub ⊓ J.stage n ≤ (seq (n + 1)).val := fun n =>
    le_sup_right.trans (hstep_seq n (seq n)).choose_spec
  have hseq_chain : ∀ n, Chain (GoodStepSub dL X_M.rep K_sub) (seq n).val (seq (n + 1)).val :=
    fun n => hchain_goodLayered (seq n).val (seq (n + 1)).val (hseq_mono n) (seq n).property (seq (n + 1)).property
  have hseq_stay : ∀ n, GoodStepSub dL X_M.rep K_sub (seq n).val (seq n).val := fun n =>
    ⟨le_rfl, (seq n).property.1,
      fun g x hx => by rw [X_M.act_rep]; exact (seq n).property.2.1 g x hx, Or.inl rfl⟩
  -- Splice the finite chains via `CharTwo.Chain.join`!
  obtain ⟨f, hf0, hf_step, hf_reach⟩ := Chain.join (fun n => (seq n).val) hseq_chain hseq_stay
  have hf_zero : f 0 = ⊥ := hf0.trans hseq0
  have hf_le : ∀ n, f n ≤ K_sub := fun n => by
    cases n with
    | zero => rw [hf_zero]; exact bot_le
    | succ n => exact (hf_step n).2.1
  have hf_stab : ∀ n (g : L.Point K), ∀ x ∈ f n, X_M.rep.onPoints g x ∈ f n := fun n => by
    cases n with
    | zero =>
      rw [hf_zero]
      exact fun _ _ hx => by rw [(Submodule.mem_bot K).mp hx, map_zero]; exact Submodule.zero_mem _
    | succ n => exact (hf_step n).2.2.choose
  refine ⟨{
    stage := f
    zero := hf_zero
    mono := monotone_nat_of_le_succ fun n => (hf_step n).1
    le := hf_le
    exhaustive := fun x hxK => by
      obtain ⟨n, hxJ⟩ := J.exhaustive x
      obtain ⟨j, hj⟩ := hf_reach (n + 1)
      exact ⟨j, hj.symm ▸ hseq_stage n ⟨hxK, hxJ⟩⟩
    stable := hf_stab
    factor := fun n => (hf_step n).2.2.choose_spec
  }⟩

/-! ### Step 3.5: Transporting `GoodFiltrationSub` and the Theorem B Good Levi Kernel Clauses -/

/-- Transport a `GoodFiltrationSub` across an `L`-equivariant linear equivalence. -/
def goodFiltrationSub_transport {M₁ M₂ : Type} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂]
    {V₁ : L.Representation M₁} {V₂ : L.Representation M₂}
    {S₁ : Submodule K M₁} {S₂ : Submodule K M₂}
    (e : M₁ ≃ₗ[K] M₂)
    (he_act : ∀ (g : L.Point K) (x : M₁), V₂.onPoints g (e x) = e (V₁.onPoints g x))
    (he_sub : ∀ x : M₁, x ∈ S₁ ↔ e x ∈ S₂)
    (G₁ : GoodFiltrationSub dL V₁ S₁) :
    GoodFiltrationSub dL V₂ S₂ where
  stage n := (G₁.stage n).map e.toLinearMap
  zero := by rw [G₁.zero, Submodule.map_bot]
  mono := fun _ _ h => Submodule.map_mono (G₁.mono h)
  le := fun n _ ⟨x, hx, hxe⟩ => hxe ▸ (he_sub x).mp (G₁.le n hx)
  exhaustive := fun y hy => by
    obtain ⟨n, hn⟩ := G₁.exhaustive (e.symm y) ((he_sub (e.symm y)).mpr (by simpa using hy))
    exact ⟨n, e.symm y, hn, e.apply_symm_apply y⟩
  stable := fun n g _ ⟨x, hx, hxe⟩ => by
    subst hxe
    exact ⟨V₁.onPoints g x, G₁.stable n g x hx, (he_act g x).symm⟩
  factor := fun n => by
    rcases G₁.factor n with heq | ⟨a, ha, q, hq_surj, hq_ker, hq_eq⟩
    · exact Or.inl (congrArg (Submodule.map e.toLinearMap) heq)
    · right
      let e_n : ((G₁.stage (n + 1)).map e.toLinearMap) →ₗ[K] G₁.stage (n + 1) :=
        { toFun := fun y => ⟨e.symm y.val, by
            obtain ⟨x, hx, hxe⟩ := y.property
            have : e.symm y.val = x := by rw [← hxe, LinearEquiv.coe_coe, e.symm_apply_apply]
            rwa [this]⟩
          map_add' := fun _ _ => Subtype.ext (map_add e.symm _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul e.symm _ _) }
      let q' : ((G₁.stage (n + 1)).map e.toLinearMap) →ₗ[K] dL.nabla a := q.comp e_n
      refine ⟨a, ha, q', fun z => ?_, fun y => ?_, fun g y => ?_⟩
      · obtain ⟨x, hx⟩ := hq_surj z
        let y : (G₁.stage (n + 1)).map e.toLinearMap := ⟨e x.val, ⟨x.val, x.property, rfl⟩⟩
        refine ⟨y, ?_⟩
        change q (e_n y) = z
        have hs : e_n y = x := Subtype.ext (e.symm_apply_apply x.val)
        rw [hs, hx]
      · change q (e_n y) = 0 ↔ y.val ∈ (G₁.stage n).map e.toLinearMap
        rw [hq_ker]
        constructor
        · intro hmem; exact ⟨e.symm y.val, hmem, e.apply_symm_apply y.val⟩
        · rintro ⟨x, hx, hxe⟩
          change e.symm y.val ∈ G₁.stage n
          rw [← hxe, LinearEquiv.coe_coe, e.symm_apply_apply]; exact hx
      · change q (e_n ⟨V₂.onPoints g y.val, _⟩) = inducedAct dL.weights a g (q (e_n y))
        rw [← hq_eq g (e_n y)]
        congr 1
        apply Subtype.ext
        change e.symm (V₂.onPoints g y.val) = V₁.onPoints g (e.symm y.val)
        apply e.injective
        rw [e.apply_symm_apply, ← he_act g (e.symm y.val), e.apply_symm_apply]

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {G : AffineGroup K B}

/-- **Theorem B Good Levi Kernel (Ext side, `thm:weights` L319–320):**
Over `[IsAlgClosed K]`, for any geometric Levi `hι : Levi.IsLevi ι` satisfying
`LeviGoodRestriction redG ι dL`, the kernel of restriction `Untwist.extend ι.pullExt`
admits a good `L`-filtration (`GoodFiltrationSub`). -/
theorem levi_good_kernel_ext_of_good (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : Levi.IsLevi ι) (dL : FL.Data)
    (hgood : LeviGoodRestriction redG ι dL) :
    Nonempty (GoodFiltrationSub dL ((G.extUntwist redG.smooth).alongHom ι).rep
      (LinearMap.ker (Untwist.extend ι.pullExt).toLinearMap)) := by
  obtain ⟨J⟩ := hgood
  have hwtL := (dL.schemeWeights_iff redL (L.extUntwist redL.smooth)).mp
    (dL.weights_and_degrees redL).ext
  obtain ⟨uN⟩ := hwtL.upper
  obtain ⟨hN⟩ := hwtL.height
  have hres_act : ∀ (g : L.Point K) (x : Untwist K G.FirstExt),
      Untwist.extend ι.pullExt (((G.extUntwist redG.smooth).alongHom ι).act g x) =
        (L.extUntwist redL.smooth).act g (Untwist.extend ι.pullExt x) := by
    intro g x
    apply (Untwist.of K L.FirstExt).symm.injective
    have h1 : ((G.extUntwist redG.smooth).alongHom ι).act g x =
        (G.extUntwist redG.smooth).act (ι.point g) x := by
      rw [AlgebraAction.act, AlgebraAction.alongHom_point, AlgebraAction.act]
      have hbase : ι.point (base (Untwist K G.FirstExt) g) =
          base (Untwist K G.FirstExt) (ι.point g) := Point.ext (AlgHom.ext fun _ => rfl)
      rw [hbase]
    rw [h1]
    change ι.pullExt (((G.extUntwist redG.smooth).act (ι.point g) x).val) =
      ((L.extUntwist redL.smooth).act g (Untwist.extend ι.pullExt x)).val
    unfold AffineGroup.extUntwist
    rw [AlgebraAction.untwist_act, AlgebraAction.untwist_act]
    change ι.pullExt (G.extAction.act (ι.point g) x.val) = L.extAction.act g (ι.pullExt x.val)
    rw [← AlgebraAction.act_rep, ← AlgebraAction.act_rep]
    have hdual : ι.dual (L.pointDual g) = G.pointDual (ι.point g) := by
      apply Dual.ext; intro b; exact (Hom.point_eval ι g b).symm
    have h := (AlgebraAction.over_action.mp ι.ext_over (L.pointDual g) x.val).symm
    rwa [hdual] at h
  exact goodFiltrationSub_ker_of_good redL
    ((G.extUntwist redG.smooth).alongHom ι) (L.extUntwist redL.smooth)
    J uN hN (Untwist.extend ι.pullExt) hres_act
    (Levi.highest_surjective redL redG ι hι FL)

/-- **Theorem B Good Levi Kernel (Tate side, `thm:weights` L319–320):**
Over `[IsAlgClosed K]`, transported from `levi_good_kernel_ext_of_good` along the compatible
canonical Theorem A splittings (`Levi.splitting_levi`). -/
theorem levi_good_kernel_tate_of_good (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : Levi.IsLevi ι) (dL : FL.Data)
    (hgood : LeviGoodRestriction redG ι dL) :
    Nonempty (GoodFiltrationSub dL ((G.tateUntwist redG.smooth).alongHom ι).rep
      (LinearMap.ker (Untwist.extend ι.pullT).toLinearMap)) := by
  obtain ⟨G_ext⟩ := levi_good_kernel_ext_of_good redL redG ι hι dL hgood
  let φG := canonicalSplittingAlgClosed redG
  let φL := canonicalSplittingAlgClosed redL
  let e : Untwist K G.FirstExt ≃ₗ[K] Untwist K G.T := (Untwist.equiv φG).toLinearEquiv
  have he_act : ∀ (g : L.Point K) (x : Untwist K G.FirstExt),
      ((G.tateUntwist redG.smooth).alongHom ι).rep.onPoints g (e x) =
        e (((G.extUntwist redG.smooth).alongHom ι).rep.onPoints g x) := by
    intro g x
    rw [AlgebraAction.act_rep, AlgebraAction.act_rep]
    have h1 : ((G.extUntwist redG.smooth).alongHom ι).act g x =
        (G.extUntwist redG.smooth).act (ι.point g) x := by
      rw [AlgebraAction.act, AlgebraAction.alongHom_point, AlgebraAction.act]
      have hbase : ι.point (base (Untwist K G.FirstExt) g) =
          base (Untwist K G.FirstExt) (ι.point g) := Point.ext (AlgHom.ext fun _ => rfl)
      rw [hbase]
    have h2 : ((G.tateUntwist redG.smooth).alongHom ι).act g (e x) =
        (G.tateUntwist redG.smooth).act (ι.point g) (e x) := by
      rw [AlgebraAction.act, AlgebraAction.alongHom_point, AlgebraAction.act]
      have hbase : ι.point (base (Untwist K G.T) g) =
          base (Untwist K G.T) (ι.point g) := Point.ext (AlgHom.ext fun _ => rfl)
      rw [hbase]
    rw [h1, h2]
    unfold AffineGroup.extUntwist AffineGroup.tateUntwist
    rw [AlgebraAction.untwist_act, AlgebraAction.untwist_act]
    apply (Untwist.of K G.T).symm.injective
    change G.tateAction.act (ι.point g) (φG x.val) = φG (G.extAction.act (ι.point g) x.val)
    exact (canonicalSplittingAlgClosed_spec redG).equivariant.act (ι.point g) x.val
  have he_sub : ∀ x : Untwist K G.FirstExt,
      x ∈ LinearMap.ker (Untwist.extend ι.pullExt).toLinearMap ↔
        e x ∈ LinearMap.ker (Untwist.extend ι.pullT).toLinearMap := by
    intro x
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    have hcomm : Untwist.extend ι.pullT (e x) = Untwist.equiv φL (Untwist.extend ι.pullExt x) := by
      apply (Untwist.of K L.T).symm.injective
      change ι.pullT (φG x.val) = φL (ι.pullExt x.val)
      exact Levi.splitting_levi redL redG ι hι
        (canonicalSplittingAlgClosed_spec redL) (canonicalSplittingAlgClosed_spec redG) x.val
    rw [hcomm]
    exact ⟨fun h => by rw [h, map_zero],
      fun h => (Untwist.equiv φL).injective (h.trans (map_zero _).symm)⟩
  exact ⟨goodFiltrationSub_transport e he_act he_sub G_ext⟩

/-- **Combined Theorem B Good Levi Kernel (`thm:weights` L319–320):**
Both restriction kernels (`Untwist.extend ι.pullExt` and `Untwist.extend ι.pullT`) admit
good `L`-filtrations under `LeviGoodRestriction`. -/
theorem levi_good_kernel_of_good (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : Levi.IsLevi ι) (dL : FL.Data)
    (hgood : LeviGoodRestriction redG ι dL) :
    Nonempty (GoodFiltrationSub dL ((G.extUntwist redG.smooth).alongHom ι).rep
      (LinearMap.ker (Untwist.extend ι.pullExt).toLinearMap)) ∧
    Nonempty (GoodFiltrationSub dL ((G.tateUntwist redG.smooth).alongHom ι).rep
      (LinearMap.ker (Untwist.extend ι.pullT).toLinearMap)) :=
  ⟨levi_good_kernel_ext_of_good redL redG ι hι dL hgood,
   levi_good_kernel_tate_of_good redL redG ι hι dL hgood⟩

end GoodLeviKernel

#print axioms factorization_levi
#print axioms extendExtHom
#print axioms extendExtHom_scalar
#print axioms extendExtHom_over
#print axioms automatic_grading_field
#print axioms factorization_field_of_good
#print axioms factorization_perfect
#print axioms goodFiltrationSub_ker_of_good
#print axioms goodFiltrationSub_transport
#print axioms levi_good_kernel_ext_of_good
#print axioms levi_good_kernel_tate_of_good
#print axioms levi_good_kernel_of_good

end
end Rev59.LeviExtensions
