import PhaseTwo.ManuscriptDegreesRational
import Extension2C.PoincareAlgebra
import CharTwo.VertexCanonicalLine
import CharTwo.VertexNormalizeOrigin
import CharTwo.VertexDualityInput

/-! # Frobenius powers of homogeneous systems of parameters -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

open CharTwo.Extension2C.PoincareAlgebra CharTwo.ExtensionA204.FaceAndDoubleRees
open Free Regular Normalize MvPolynomial

section
variable {R : Type} [CommRing R] [Algebra K R] {H : ℤ → R → Prop}
    {n : ℕ} {ι : Type} [Fintype ι] {x : ι → R}

omit [CharP K 2] in
theorem power_system (L : Grading (algebraMap K R) H) (h : System K H n x) (k : ℕ) :
    System K H (2^k*n) (fun i => x i ^ (2^k)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    let u : ι → R := fun i => x i ^ (2^k)
    let y : ι → MvPolynomial ι K := fun i => X i ^ 2
    have hn : Normalized (L.part (2^k*n : ℕ)) u := ⟨ih.degree,ih.injective,ih.finite⟩
    have hf : (aeval (R := K) y).toRingHom.Finite := by
      let S := Normalize.base K y
      have int {a : MvPolynomial ι K} (ha : a ∈ S) : IsIntegral S a :=
        isIntegral_algebraMap (R := ↥S) (x := ⟨a,ha⟩)
      have : Algebra.IsIntegral S (MvPolynomial ι K) := by
        constructor
        intro a
        induction a using MvPolynomial.induction_on with
        | C c => exact int (S.algebraMap_mem c)
        | add _ _ ha hb => exact ha.add hb
        | mul_X _ i ha => exact ha.mul (IsIntegral.of_pow (by decide : 0 < 2) (int (mem_base y i)))
      exact Normalize.finite_aeval y
    have he : (aeval u).comp (aeval y) = aeval (R := K) (fun i => u i ^ 2) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,aeval_X,aeval_X]
      exact (map_pow (aeval u) (X i) 2).trans (by rw [aeval_X])
    have hs : System K H (2*(2^k*n)) (fun i => u i ^ 2) := by
      refine ⟨Nat.mul_pos (by decide) ih.pos,fun i => ?_,hn.square_injective,?_⟩
      · rw [Nat.cast_mul]
        exact L.power (ih.degree i) 2
      · rw [← he]
        exact ih.finite.comp hf
    rw [pow_succ',mul_assoc]
    simpa only [pow_mul,show ∀ i, (x i ^ 2) ^ (2^k) = (u i)^2 from fun i => by
      dsimp [u]; rw [← pow_mul,← pow_mul,mul_comm]] using hs
end

theorem connected : Free.Connected K G.untwistPart := by
  intro x hx
  obtain ⟨a,ha⟩ := G.cup_zero_scalar _ hx
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  refine ⟨c,?_⟩
  change algebraMap K G.H (c^2) = Untwist.val x
  rw [hc,Algebra.algebraMap_eq_smul_one,←ha]
  rfl

include red in
theorem parameters (k : ℕ) :
    ∃ (σ : Type) (_ : Fintype σ) (u : σ → B) (e : ℕ),
      Fintype.card σ = d.D ∧ d.D ≤ e * d.D ∧
      (∀ i, u i ∈ G.untwistGrading.part (e : ℤ)) ∧
      (∃ r : σ → B, ∀ i, u i = r i ^ (2^k)) ∧
      Regular.Chain u ∅ ∧ PairingAt K u G.untwistPart (e * d.D - d.D) := by
  obtain ⟨⟨m,σ,β,hσ,hβ,w,x,g,b,τ,P,hcard,hb,hτ⟩,hdom⟩ := d.cup_normalization red
  let : IsDomain B := hdom
  let r := Untwist.of K G.H ∘ x
  let v := Untwist.of K G.H ∘ g
  have hP : Presentation K G.untwistPart m w r v := by
    refine ⟨P.pos,P.bound,P.parameter,P.generator,?_,?_⟩
    · have h := P.independent
      rw [linearIndependent_iff'] at h ⊢
      intro S c he j hj
      apply (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
      apply h S (fun i => c i ^ 2) _ j hj
      have ht := congrArg (Untwist.of K G.H).symm he
      rw [map_sum,map_zero] at ht
      refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) ht
      exact (Untwist.val_smul (c i) (word r v i)).symm
    · apply Submodule.eq_top_iff'.mpr
      intro y
      have hy : Untwist.val y ∈ Submodule.span K (Set.range (word x g)) := by rw [P.spanning];trivial
      change Untwist.of K G.H (Untwist.val y) ∈ _
      generalize Untwist.val y = z at hy ⊢
      induction hy using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨i,rfl⟩ := ht
        exact Submodule.subset_span ⟨i,rfl⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ h j => exact Submodule.add_mem _ h j
      | smul a t _ h =>
        obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
        have he : Untwist.of K G.H (a • t) = c • (Untwist.of K G.H t) := by
          apply (Untwist.of K G.H).symm.injective
          exact (show a • t = c^2 • t by rw [hc]).trans (Untwist.val_smul c (Untwist.of K G.H t)).symm
        rw [he]
        exact Submodule.smul_mem _ _ h
  have hs : System K G.untwistPart m r := by
    refine ⟨hP.pos,hP.parameter,?_,hP.finite⟩
    intro f t h
    have he := congrArg (fun z => hP.coord b (z*v b)) h
    simpa [hP.coord_eval] using he
  have hscaled : Presentation K (rescalePart G.untwistPart 1) (1 * m) (fun i => 1*w i) r v := by
    have he : rescalePart G.untwistPart 1 = G.untwistPart := by
      funext j z
      simp [rescalePart]
    simpa [he] using hP
  have hshift : m * Fintype.card σ = d.D + w b := by
    rw [hcard,hb,Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ P.pos)]
  have ht := power_system G.untwistGrading hs k
  obtain ⟨_,hch,hlo,hpair,_⟩ := poincare_of_rescaled_presentation
    G.untwistGrading connected (by decide) P.pos hscaled ⟨τ,hτ⟩ hshift ht
  rw [←hcard] at hlo hpair
  exact ⟨σ,hσ,_,_,hcard.symm,hlo,ht.degree,⟨r,fun _ => rfl⟩,hch,hpair⟩


end Rational

end
end PhaseTwo.ManuscriptDegrees
