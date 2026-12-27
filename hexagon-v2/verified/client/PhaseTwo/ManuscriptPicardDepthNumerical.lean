import PhaseTwo.ManuscriptPicardDepthGenerators
import PhaseTwo.ManuscriptPicardRegularFibre
import PhaseTwo.BranchDimension

/-!
# Numerical form of the normality argument

Suppose an affine scheme in n variables has irreducible support and
dimension at most n−r, with at most r local equations. The scheme is
reduced and normal if its nonsmooth locus has dimension at most n−r−2.
The proof does not require any choice of a regular sequence.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

open CharTwo PhaseTwo.Rep
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [IsAlgClosed K]
    {n r : ℕ} {q : Poly (Fin n) K →ₐ[K] A}

def bad (K A : Type) [Field K] [CommRing A] [Algebra K A] : Ideal A :=
  Ideal.span {c : A | InfSmooth K (Localization.Away c)}

omit [IsAlgClosed K] in
theorem comap_dim (hq : Function.Surjective q) (J : Ideal A) :
    ringKrullDim (Poly (Fin n) K ⧸ J.comap q.toRingHom) = ringKrullDim (A ⧸ J) := by
  let u := (Ideal.Quotient.mkₐ K J).comp q
  have hu : Function.Surjective u := (Ideal.Quotient.mkₐ_surjective K J).comp hq
  have hk : J.comap q.toRingHom = RingHom.ker u := by
    ext x
    change q x ∈ J ↔ Ideal.Quotient.mk J (q x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
  rw [hk]
  exact (Ideal.quotientKerAlgEquivOfSurjective hu).toRingEquiv.ringKrullDim

theorem section_codim [IsDomain A] (hq : Function.Surjective q)
    (hd : (r : WithBot ℕ∞) + ringKrullDim A ≤ (n : WithBot ℕ∞))
    {a : Poly (Fin n) K} (ha : q a ≠ 0) : Codim (adjoin (RingHom.ker q) a) (r+1) := by
  intro P hp hi
  have hl : RingHom.ker q ≤ P := le_trans le_sup_left hi
  have he : a ∈ P := hi (mem_adjoin.mpr ⟨1,by simp⟩)
  let : (RingHom.ker q).IsPrime := RingHom.ker_isPrime _
  let f := Ideal.Quotient.factorₐ K hl
  have hn : ¬ Function.Injective f := by
    intro hf
    have h : Ideal.Quotient.mk (RingHom.ker q) a = 0 :=
      hf ((Ideal.Quotient.eq_zero_iff_mem.mpr he).trans (map_zero _).symm)
    exact ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hlt := Branch.dim_drop (f := f) (Ideal.Quotient.factor_surjective hl) hn
  rw [(Ideal.quotientKerAlgEquivOfSurjective hq).toRingEquiv.ringKrullDim] at hlt
  let := Algebra.FiniteType.of_surjective q hq
  obtain ⟨m,hm⟩ := Local.affine_dim K A
  obtain ⟨l,hl⟩ := Local.affine_dim K (Poly (Fin n) K ⧸ P)
  apply grade_of_dimension
  rw [hl,Fintype.card_fin,← Nat.cast_add]
  rw [hm,hl] at hlt
  rw [hm,← Nat.cast_add] at hd
  have h₁ : l < m := by exact_mod_cast hlt
  have h₂ : r+m ≤ n := by exact_mod_cast hd
  exact_mod_cast (by omega : r+1+l ≤ n)

omit [IsAlgClosed K] in
theorem over_preimage {I : Ideal A} {J : Ideal (Poly (Fin n) K)}
    (h : I ≤ (J.map q.toRingHom).radical) (hq : Function.Surjective q) (hk : RingHom.ker q ≤ J) :
    I.comap q.toRingHom ≤ J.radical := by
  refine le_trans (Ideal.comap_mono h) ?_
  rw [Ideal.comap_radical]
  apply Ideal.radical_mono
  intro x hx
  obtain ⟨y,hy,he⟩ := (Ideal.mem_map_iff_of_surjective _ hq).mp hx
  have hm : x-y ∈ RingHom.ker q := by rw [RingHom.mem_ker,map_sub,he]; exact sub_self _
  simpa using J.add_mem (hk hm) hy

theorem test_local (hq : Function.Surjective q) {Q : Ideal (Poly (Fin n) K)}
    (hk : RingHom.ker q ≤ Q) (hc : Codim Q r) (hg : LocalGenerators Q r)
    (hb : Codim ((bad K A).comap q.toRingHom) (r+1))
    {x : Poly (Fin n) K}
    (h : ∀ t : A, InfSmooth K (Localization.Away t) → ∃ m : ℕ, t^m*q x ∈ Q.map q.toRingHom) :
    x ∈ Q := by
  refine membership_local K hc hg hb (over_preimage ?_ hq (hk.trans (le_ann _ _)))
  apply Ideal.span_le.mpr
  intro t ht
  obtain ⟨m,hm⟩ := h t ht
  obtain ⟨a,rfl⟩ := hq t
  obtain ⟨y,hy,he⟩ := (Ideal.mem_map_iff_of_surjective _ hq).mp hm
  have hm' : a^m*x - y ∈ RingHom.ker q := by
    rw [RingHom.mem_ker,map_sub,map_mul,map_pow,he,sub_self]
  have h₁ : a^m ∈ annihilator Q x := show a^m*x ∈ Q from by
    simpa using Q.add_mem (hk hm') hy
  exact ⟨m,by rw [← map_pow]; exact Ideal.mem_map_of_mem _ h₁⟩

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
