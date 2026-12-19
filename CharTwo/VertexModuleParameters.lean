import CharTwo.VertexGradedQuotient
import CharTwo.VertexFiniteResidue

/-!
# Detecting a homogeneous system of parameters by its fiber

For a positively graded algebra, a finite-dimensional quotient by degree-two
elements implies module finiteness over the polynomial ring they define.
This is a graded Nakayama argument using finite homogeneous decompositions.
The converse follows by killing the polynomial variables in a finite module.
Neither assertion uses a regularity or socle hypothesis.
-/

noncomputable section
namespace CharTwo.Vertex.Regular

open MvPolynomial
set_option autoImplicit false
variable {σ K R : Type} [Field K] [CommRing R] [Algebra K R]
  {H : ℤ → R → Prop} {r : σ → R} [Fintype σ]

/-- An actual homogeneous polynomial normalization. -/
structure QuadraticSystem (K : Type) [Field K] [Algebra K R]
    (r : σ → R) (H : ℤ → R → Prop) : Prop where
  degree (i) : H 2 (r i)
  injective : Function.Injective (aeval (R := K) r)
  finite : (aeval (R := K) r).toRingHom.Finite

theorem finite_residue_of_finite (h : (aeval (R := K) r).toRingHom.Finite) :
    Module.Finite K (R ⧸ generated r Finset.univ) := by
  let I := generated r Finset.univ
  let f := aeval (R := K) r
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K (Poly σ K) R := IsScalarTower.of_algebraMap_eq fun a =>
    (f.commutes a).symm
  let : Module.Finite (Poly σ K) R := h
  apply finite_of_integral_quotient_image (K := K) (A := Poly σ K) I
  intro p
  have he : (Ideal.Quotient.mkₐ K I).comp f = aeval (0 : σ → R ⧸ I) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,show f = aeval (R := K) r from rfl,aeval_X,aeval_X,
      Ideal.Quotient.mkₐ_eq_mk,Pi.zero_apply,Ideal.Quotient.eq_zero_iff_mem]
    exact generator_mem _ (Finset.mem_univ i)
  change IsIntegral K (((Ideal.Quotient.mkₐ K I).comp f) p)
  rw [he,aeval_zero]
  exact isIntegral_algebraMap

theorem QuadraticSystem.finite_residue (h : QuadraticSystem K r H) :
    Module.Finite K (R ⧸ generated r Finset.univ) :=
  finite_residue_of_finite h.finite

variable (G : Grading (algebraMap K R) H)

include G in
theorem Grading.finite_aeval (hr : ∀ i, H 2 (r i))
    [Module.Finite K (R ⧸ generated r Finset.univ)] :
    (aeval (R := K) r).toRingHom.Finite := by
  classical
  let I := generated r Finset.univ
  let f := aeval (R := K) r
  let := f.toRingHom.toAlgebra
  obtain ⟨m,g,hg⟩ := Module.Finite.exists_fin (R := K) (M := R ⧸ I)
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice fun i => Ideal.Quotient.mk_surjective (g i)
  obtain ⟨T,hT⟩ := Classical.axiomOfChoice fun i => G.decompose (u i)
  let S : Finset R := Finset.univ.biUnion fun i => (T i).image (fun q => G.proj q (u i))
  let A := Submodule.span (Poly σ K) (S : Set R)
  have hm (q : ℤ) (i : Fin m) : G.proj q (u i) ∈ A := by
    have he := congrArg (G.proj q) (hT i)
    rw [map_sum] at he
    rw [← he]
    apply A.sum_mem
    intro p hp
    rw [G.on_pure (G.homogeneous p _)]
    split
    · exact Submodule.subset_span (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩)
    exact A.zero_mem
  have hgen : ∀ n : ℕ, ∀ q : ℤ, q < n → ∀ x, H q x → x ∈ A := by
    intro n
    induction n with
    | zero =>
      intro q hq x hx
      rw [G.positive (by omega) hx]
      exact A.zero_mem
    | succ n ih =>
      intro q hq x hx
      have hmem : Ideal.Quotient.mk I x ∈ Submodule.span K (Set.range g) := by
        rw [hg];exact Submodule.mem_top
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
      have hi : x - ∑ i, algebraMap K R (c i) * u i ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub,map_sum,sub_eq_zero,← hc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul,Ideal.Quotient.mk_algebraMap,hu,Algebra.smul_def]
      obtain ⟨a,ha⟩ := generated_sum hi
      have he := congrArg (G.proj q) ha
      rw [map_sub,G.fixed hx,map_sum,map_sum] at he
      rw [sub_eq_iff_eq_add'.mp he]
      apply A.add_mem
      · apply A.sum_mem
        intro i _
        rw [G.times (G.scalar _),sub_zero]
        have hv := A.smul_mem (C (c i) : Poly σ K) (hm q i)
        rw [Algebra.smul_def] at hv
        change f (C (c i)) * G.proj q (u i) ∈ A at hv
        rwa [show f = aeval (R := K) r from rfl,aeval_C] at hv
      apply A.sum_mem
      intro i _
      rw [G.times (hr _)]
      have hv := A.smul_mem (X i : Poly σ K)
        (ih (q-2) (by omega) _ (G.homogeneous (q-2) (a i)))
      rw [Algebra.smul_def] at hv
      change f (X i) * _ ∈ A at hv
      rwa [show f = aeval (R := K) r from rfl,aeval_X] at hv
  change Module.Finite (Poly σ K) R
  refine ⟨S,top_unique ?_⟩
  intro x _
  obtain ⟨U,hU⟩ := G.decompose x
  rw [← hU]
  exact A.sum_mem fun q _ => hgen (q.toNat+1) q (by omega) _ (G.homogeneous _ _)

end CharTwo.Vertex.Regular
