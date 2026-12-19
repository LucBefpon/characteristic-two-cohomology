import CharTwo.VertexOrbitOpenFlat
import CharTwo.VertexClosedImmersion
import CharTwo.LocalSpectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Central isogenies of affine group schemes

A central isogeny `π : L.Hom G` is a finite, faithfully flat morphism whose
scheme-theoretic kernel lies in the center of `L` on every commutative test
algebra. Faithful flatness alone identifies `k[G]` with the scheme-theoretic
`ker π`-invariants of `k[L]`; finiteness and algebraic closure yield
surjectivity, closedness, and finite kernels on ground-field points.
-/

namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]

/-- Any module-faithful extension (`FaithfulTensor`) is faithfully flat in the
sense of `OrbitOpen.Faithful` (both flat and pure). -/
theorem faithful_of_monomorphism {R U : Type} [CommRing R] [CommRing U] [Algebra R U]
    (h : ∀ {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (f : M →ₗ[R] N), Function.Injective (f.lTensor U) ↔ Function.Injective f) :
    OrbitOpen.Faithful R U := by
  refine ⟨fun f hf => (h f).mpr hf, fun M _ _ x y hxy => ?_⟩
  set m : M := x - y
  have hm : (1 : U) ⊗ₜ[R] m = 0 := by
    rw [TensorProduct.tmul_sub, sub_eq_zero]
    exact hxy
  let φ : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
  let I : Submodule R R := LinearMap.ker φ
  let Q := R ⧸ I
  let g : Q →ₗ[R] M := Submodule.liftQ I φ le_rfl
  have hg_inj : Function.Injective g :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot I φ le_rfl (le_refl _))
  have h1 : (1 : U) ⊗ₜ[R] (Submodule.Quotient.mk (1 : R) : Q) = 0 := by
    apply (h g).mpr hg_inj
    rw [LinearMap.lTensor_tmul, map_zero]
    have hg1 : g (Submodule.Quotient.mk (1 : R) : Q) = m := by
      change φ 1 = m
      simp [φ]
    rw [hg1]
    exact hm
  have hzero : ∀ z : U ⊗[R] Q, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [ha, hb, add_zero]
    | tmul u q =>
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
      have hq : (Submodule.Quotient.mk r : Q) = r • Submodule.Quotient.mk (1 : R) := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      have hsm : (r • u) ⊗ₜ[R] (Submodule.Quotient.mk (1 : R) : Q) =
          (r • u) • ((1 : U) ⊗ₜ[R] (Submodule.Quotient.mk (1 : R) : Q)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hq, ← TensorProduct.smul_tmul, hsm, h1, smul_zero]
  have hz_inj : Function.Injective ((0 : Q →ₗ[R] PUnit).lTensor U) :=
    fun a b _ => (hzero a).trans (hzero b).symm
  have hq0 : (Submodule.Quotient.mk (1 : R) : Q) = 0 :=
    (h (0 : Q →ₗ[R] PUnit)).mp hz_inj rfl
  have h1m : (1 : R) ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hq0
  have : m = 0 := by simpa [I, φ] using h1m
  exact sub_eq_zero.mp this

/-- A central isogeny of affine group schemes: finite, faithfully flat, and
having scheme-theoretically central kernel on every commutative test algebra. -/
structure CentralIsogeny {L : AffineGroup K A} {G : AffineGroup K B}
    (π : L.Hom G) : Prop where
  finite : letI := π.pull.toRingHom.toAlgebra; Module.Finite B A
  faithful : OrbitOpen.FaithfullyFlat π.pull.toRingHom
  central : ∀ (R : Type) [CommRing R] [Algebra K R] (c : L.Point R),
    π.point c = 1 → c ∈ Subgroup.center (L.Point R)

namespace CentralIsogeny
variable {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G} (hπ : CentralIsogeny π)
include hπ

theorem pull_injective : Function.Injective π.pull := by
  let : Algebra B A := π.pull.toRingHom.toAlgebra
  intro b₁ b₂ h
  apply hπ.faithful.pure B
  change (1 : A) ⊗ₜ[B] b₁ = (1 : A) ⊗ₜ[B] b₂
  rw [← mul_one b₁, ← smul_eq_mul, ← TensorProduct.smul_tmul,
    ← mul_one b₂, ← smul_eq_mul, ← TensorProduct.smul_tmul]
  change (π.pull b₁ * 1) ⊗ₜ[B] (1 : B) = (π.pull b₂ * 1) ⊗ₜ[B] (1 : B)
  rw [h]

theorem mem_range_of_tensor_eq {a : A}
    (h : letI := π.pull.toRingHom.toAlgebra; (1 : A) ⊗ₜ[B] a = a ⊗ₜ[B] (1 : A)) :
    a ∈ π.pull.range := by
  let : Algebra B A := π.pull.toRingHom.toAlgebra
  let S : Submodule B A := Submodule.span B {(1 : A)}
  let q : A →ₗ[B] A ⧸ S := S.mkQ
  have hq : q a = 0 := by
    apply hπ.faithful.pure (A ⧸ S)
    have e := congrArg (q.lTensor A) h
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul] at e
    have h1 : q 1 = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span rfl)
    rw [h1, TensorProduct.tmul_zero] at e
    simpa [TensorProduct.mk_apply] using e
  have haS : a ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hq
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp haS
  refine ⟨b, ?_⟩
  rw [Algebra.smul_def, mul_one] at hb
  exact hb

/-- Scheme-theoretic quotient property: `k[G] = k[L]^{ker π}` for right
translation by the kernel on all commutative test algebras. -/
theorem rightInvariants_eq (a : A) :
    a ∈ π.pull.range ↔
      ∀ (R : Type) [CommRing R] [Algebra K R] (x c : L.Point R),
        π.point c = 1 → (x * c).eval a = x.eval a := by
  constructor
  · rintro ⟨b, rfl⟩ R _ _ x c hc
    change (π.point (x * c)).eval b = (π.point x).eval b
    rw [map_mul, hc, mul_one]
  · intro h
    let : Algebra B A := π.pull.toRingHom.toAlgebra
    let : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq fun k => (π.pull.commutes k).symm
    let R := A ⊗[B] A
    let i₁ : A →ₐ[K] R := (includeLeft (R := B) (S := B) (A := A) (B := A)).restrictScalars K
    let i₂ : A →ₐ[K] R := (includeRight (R := B) (A := A) (B := A)).restrictScalars K
    let x₁ : L.Point R := ⟨i₁⟩
    let x₂ : L.Point R := ⟨i₂⟩
    have hπeq : π.point x₁ = π.point x₂ := by
      apply Point.ext
      apply AlgHom.ext
      intro b
      have hb : π.pull b = b • (1 : A) := by
        rw [Algebra.smul_def, mul_one]
        rfl
      change (π.pull b) ⊗ₜ[B] (1 : A) = (1 : A) ⊗ₜ[B] (π.pull b)
      rw [hb, TensorProduct.smul_tmul]
    have hc : π.point (x₁⁻¹ * x₂) = 1 := by
      rw [map_mul, map_inv, hπeq, inv_mul_cancel]
    have he := h R x₁ (x₁⁻¹ * x₂) hc
    rw [mul_inv_cancel_left] at he
    exact hπ.mem_range_of_tensor_eq he

/-- By centrality of `ker π`, left and right `ker π`-invariants coincide with `k[G]`. -/
theorem leftInvariants_eq (a : A) :
    a ∈ π.pull.range ↔
      ∀ (R : Type) [CommRing R] [Algebra K R] (x c : L.Point R),
        π.point c = 1 → (c * x).eval a = x.eval a := by
  rw [hπ.rightInvariants_eq]
  refine forall₅_congr fun R _ _ x c => imp_congr_right fun hc => ?_
  rw [Subgroup.mem_center_iff.mp (hπ.central R c hc) x]

theorem exists_point_over [IsAlgClosed K] [Algebra.FiniteType K A]
    (I : Ideal A) (y : G.Point K) (hI : I.comap π.pull ≤ RingHom.ker y.eval) :
    ∃ x : L.Point K, I ≤ RingHom.ker x.eval ∧ π.point x = y := by
  let : Algebra B A := π.pull.toRingHom.toAlgebra
  let : Module.Finite B A := hπ.finite
  let : Algebra.IsIntegral B A := Algebra.IsIntegral.of_finite B A
  let M : Ideal B := RingHom.ker y.eval
  have hM : M.IsMaximal := by
    have hsurj : Function.Surjective y.eval := fun k => ⟨algebraMap K B k, y.eval.commutes k⟩
    exact RingHom.ker_isMaximal_of_surjective y.eval.toRingHom hsurj
  obtain ⟨Q, hIQ, hQp, hQover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral M I hI
  have hQmax : Q.IsMaximal :=
    Ideal.IsIntegral.isMaximal_of_isMaximal_under (R := B) Q (by
      rw [hQover]
      exact hM)
  obtain ⟨f, hf⟩ := Vertex.maximal_character K Q
  refine ⟨⟨f⟩, hf.symm ▸ hIQ, Point.ext (AlgHom.ext fun b => ?_)⟩
  have hsub : b - algebraMap K B (y.eval b) ∈ M := by
    change y.eval (b - algebraMap K B (y.eval b)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hmem : π.pull (b - algebraMap K B (y.eval b)) ∈ Q := by
    rw [← hQover] at hsub
    exact hsub
  rw [← hf] at hmem
  change f (π.pull (b - algebraMap K B (y.eval b))) = 0 at hmem
  rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply,
    sub_eq_zero] at hmem
  exact hmem

theorem point_surjective [IsAlgClosed K] [Algebra.FiniteType K A] :
    Function.Surjective (π.point (R := K)) := by
  intro y
  obtain ⟨x, _, hxy⟩ := hπ.exists_point_over ⊥ y (by
    intro b hb
    have hb0 : π.pull b = 0 := hb
    have : b = 0 := hπ.pull_injective (hb0.trans (map_zero π.pull).symm)
    rw [this]
    exact map_zero y.eval)
  exact ⟨x, hxy⟩

theorem image_closed [IsAlgClosed K] [Algebra.FiniteType K A]
    {Z : Set (L.Point K)} (hZ : L.Closed Z) : G.Closed (π.point '' Z) := by
  let I : Ideal A := {
    carrier := {a | ∀ x ∈ Z, x.eval a = 0}
    zero_mem' := fun x _ => map_zero x.eval
    add_mem' := fun ha hb x hx => by rw [map_add, ha x hx, hb x hx, add_zero]
    smul_mem' := fun a b hb x hx => by rw [smul_eq_mul, map_mul, hb x hx, mul_zero] }
  intro y hy
  have hnot : ¬ I.comap π.pull ≤ RingHom.ker y.eval := by
    intro hle
    obtain ⟨x, hxI, rfl⟩ := hπ.exists_point_over I y hle
    have hxZ : x ∈ Z := by
      by_contra hxn
      obtain ⟨f, hf, hfx, hfZ⟩ := hZ x hxn
      obtain ⟨a, ha⟩ := hf.represent
      have haI : a ∈ I := fun z hz => (ha z).symm.trans (hfZ z hz)
      exact hfx ((ha x).trans (hxI haI))
    exact hy ⟨x, hxZ, rfl⟩
  obtain ⟨b, hbI, hby⟩ := Set.not_subset.mp hnot
  refine ⟨fun g => g.eval b, ⟨1, fun _ => b, fun _ => 1, fun _ => by simp⟩, hby, ?_⟩
  rintro _ ⟨x, hxZ, rfl⟩
  exact hbI x hxZ

omit hπ in
private theorem linearIndependent_algHoms_aux {C : Type} [CommRing C] [Algebra K C]
    (s : Finset (C →ₐ[K] K)) :
    ∀ c : (C →ₐ[K] K) → K, ∑ g ∈ s, c g • g.toLinearMap = 0 → ∀ g ∈ s, c g = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _ _ hg; exact (Finset.notMem_empty _ hg).elim
  | @insert f s hfs ih =>
    intro c hc
    have hkill (a : C) : ∑ g ∈ s, (c g * (g a - f a)) • g.toLinearMap = 0 := by
      apply LinearMap.ext
      intro x
      have h1 : c f * (f a * f x) + ∑ g ∈ s, c g * (g a * g x) = 0 := by
        have e := LinearMap.congr_fun hc (a * x)
        rw [Finset.sum_insert hfs, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, LinearMap.zero_apply] at e
        simpa only [LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, map_mul] using e
      have h2 : c f * f x + ∑ g ∈ s, c g * g x = 0 := by
        have e := LinearMap.congr_fun hc x
        rw [Finset.sum_insert hfs, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, LinearMap.zero_apply] at e
        simpa only [LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul] using e
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      calc ∑ g ∈ s, ((c g * (g a - f a)) • g.toLinearMap) x
          = ∑ g ∈ s, (c g * (g a * g x) - f a * (c g * g x)) :=
            Finset.sum_congr rfl fun g _ => by
              simp only [LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul]
              ring
        _ = (∑ g ∈ s, c g * (g a * g x)) - f a * ∑ g ∈ s, c g * g x := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (c f * (f a * f x) + ∑ g ∈ s, c g * (g a * g x)) -
              f a * (c f * f x + ∑ g ∈ s, c g * g x) := by ring
        _ = 0 := by rw [h1, h2, mul_zero, sub_zero]
    have hcs : ∀ g ∈ s, c g = 0 := by
      intro g hg
      have hne : g ≠ f := fun he => hfs (he ▸ hg)
      have hex : ∃ a : C, g a ≠ f a := by
        by_contra! hall
        exact hne (AlgHom.ext hall)
      obtain ⟨a, ha⟩ := hex
      have h0 := ih (fun h => c h * (h a - f a)) (hkill a) g hg
      exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr ha)
    have hcf : c f = 0 := by
      have e := LinearMap.congr_fun hc 1
      rw [Finset.sum_insert hfs, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.zero_apply] at e
      have hsum : ∑ g ∈ s, (c g • g.toLinearMap) 1 = 0 :=
        Finset.sum_eq_zero fun g hg => by rw [hcs g hg, zero_smul, LinearMap.zero_apply]
      rw [hsum, add_zero] at e
      simpa only [AlgHom.toLinearMap_apply, smul_eq_mul, map_one, mul_one] using e
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hcf
    · exact hcs g hg

/-- Ground-field points in the kernel of a central isogeny form a finite group. -/
theorem ker_finite : Finite ((π.point (R := K)).ker) := by
  classical
  let : Algebra B A := π.pull.toRingHom.toAlgebra
  let : Module.Finite B A := hπ.finite
  let J : Ideal A := Ideal.map π.pull G.m
  let F := A ⧸ J
  have hfinF : Module.Finite K F := by
    obtain ⟨s, hs⟩ := ‹Module.Finite B A›.fg_top
    refine Module.Finite.of_fg_top ⟨s.image (Ideal.Quotient.mkₐ K J), ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ Submodule.span B (s : Set A) := by rw [hs]; trivial
    clear ‹_ ∈ (⊤ : Submodule K F)›
    induction ha using Submodule.span_induction with
    | mem a ha =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      change Ideal.Quotient.mk J (x + y) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul b y _ hy =>
      change Ideal.Quotient.mk J (π.pull b * y) ∈ _
      have hb : b = algebraMap K B (G.ε b) + (b - algebraMap K B (G.ε b)) := by ring
      have hbm : b - algebraMap K B (G.ε b) ∈ G.m := by
        change G.ε (b - algebraMap K B (G.ε b)) = 0
        rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
      have h0 : Ideal.Quotient.mk J (π.pull (b - algebraMap K B (G.ε b)) * y) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact J.mul_mem_right y (Ideal.mem_map_of_mem π.pull hbm)
      rw [hb, map_add, add_mul, map_add, h0, add_zero, AlgHom.commutes, ← Algebra.smul_def,
        show Ideal.Quotient.mk J (G.ε b • y) = G.ε b • Ideal.Quotient.mk J y from
          map_smul (Ideal.Quotient.mkₐ K J) (G.ε b) y]
      exact Submodule.smul_mem _ (G.ε b) hy
  have hlin : LinearIndependent K (fun f : F →ₐ[K] K => f.toLinearMap) := by
    rw [linearIndependent_iff']
    intro s c hc g hg
    exact linearIndependent_algHoms_aux (K := K) s c hc g hg
  have hfinHom : Finite (F →ₐ[K] K) := by
    let : Module.Finite K (F →ₗ[K] K) := inferInstance
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let n := Module.finrank K (F →ₗ[K] K)
    let e := Infinite.natEmbedding (F →ₐ[K] K)
    let emb : Fin (n + 1) → (F →ₐ[K] K) := fun i => e i.val
    have hemb : Function.Injective emb := fun i j hij =>
      Fin.ext (e.injective hij)
    have hle := (hlin.comp emb hemb).fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    omega
  have hJ (c : (π.point (R := K)).ker) : ∀ a ∈ J, c.val.eval a = 0 := by
    have hle : J ≤ RingHom.ker c.val.eval.toRingHom := by
      refine Ideal.map_le_iff_le_comap.mpr fun b hb => ?_
      change c.val.eval (π.pull b) = 0
      rw [← Hom.point_eval, show π.point c.val = 1 from c.property]
      exact hb
    exact fun a ha => hle ha
  refine Finite.of_injective (f := fun c : (π.point (R := K)).ker =>
      Ideal.Quotient.liftₐ J c.val.eval (hJ c)) ?_
  intro c₁ c₂ h
  apply Subtype.ext
  apply Point.ext
  apply AlgHom.ext
  intro a
  exact DFunLike.congr_fun h (Ideal.Quotient.mk J a)

end CentralIsogeny
end
end CharTwo.AffineGroup
