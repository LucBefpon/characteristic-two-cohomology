import PhaseTwo.ManuscriptPicardTranslation

/-!
# Compound matrices over arbitrary commutative rings

Traces on exterior powers will test the support of the
character fibre in §10.3, including in small positive characteristic.
We construct these representations by their minors. The proof
of the rectangular determinant formula uses the expansion in the
proof of `Matrix.det_mul`.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Compound

open Matrix Finset Equiv

variable {R S ι : Type} [CommRing R] [CommRing S] {k : ℕ} [Fintype ι] [DecidableEq ι]

abbrev Index (ι : Type) (k : ℕ) := {s : Finset ι // s.card = k}

def order (s : Index ι k) : Fin k ≃ ↥s.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans s.property)).symm

def pick (s : Index ι k) : Fin k → ι := Subtype.val ∘ order s

omit [Fintype ι] [DecidableEq ι] in
theorem pick_injective (s : Index ι k) : Function.Injective (pick s) :=
  Subtype.val_injective.comp (order s).injective

omit [Fintype ι] [DecidableEq ι] in
theorem mem_iff (s : Index ι k) (x : ι) : x ∈ s.val ↔ ∃ i, pick s i = x := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := (order s).surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (order s i).property

def coords (v : Index ι k × Perm (Fin k)) : Fin k → ι := pick v.1 ∘ v.2

omit [Fintype ι] [DecidableEq ι] in
theorem coords_injective : Function.Injective (coords (ι := ι) (k := k)) := by
  rintro ⟨s,σ⟩ ⟨t,τ⟩ h
  have he (i : Fin k) : pick s (σ i) = pick t (τ i) := congrFun h i
  have hs : s = t := by
    apply Subtype.ext
    ext x
    rw [mem_iff,mem_iff]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨τ (σ.symm i),by rw [← he,Equiv.apply_symm_apply]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ (τ.symm i),by rw [he,Equiv.apply_symm_apply]⟩
  subst t
  exact Prod.ext rfl (Equiv.ext fun i => pick_injective s (he i))

omit [Fintype ι] in
theorem coords_surj (f : Fin k → ι) (hf : Function.Injective f) :
    ∃ v, coords v = f := by
  let s : Index ι k := ⟨univ.image f,by rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin]⟩
  let u : Fin k → ↥s.val := fun i => ⟨f i,mem_image_of_mem f (mem_univ _)⟩
  have hu : Function.Bijective u := by
    refine (Fintype.bijective_iff_injective_and_card u).mpr ⟨?_,?_⟩
    · intro i j he
      exact hf (congrArg Subtype.val he)
    rw [Fintype.card_fin,Fintype.card_coe,s.property]
  let σ := (Equiv.ofBijective u hu).trans (order s).symm
  refine ⟨(s,σ),funext (fun i => ?_)⟩
  change ((order s) ((order s).symm (u i))).val = _
  rw [Equiv.apply_symm_apply]

theorem sum_coords (g : (Fin k → ι) → R) :
    (∑ f : Fin k → ι with Function.Injective f, g f) =
      ∑ s : Index ι k, ∑ σ : Perm (Fin k), g (pick s ∘ σ) := by
  symm
  refine (Fintype.sum_prod_type (fun v : Index ι k × Perm (Fin k) => g (coords v))).symm.trans ?_
  refine Finset.sum_bij (fun v _ => coords v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v _
    exact mem_filter.mpr ⟨mem_univ _,(pick_injective _).comp v.2.injective⟩
  · intro v _ w _ h
    exact coords_injective h
  intro f hf
  obtain ⟨v,hv⟩ := coords_surj f (mem_filter.mp hf).2
  exact ⟨v,mem_univ _,hv⟩

omit [DecidableEq ι] in
theorem expansion (A : Matrix (Fin k) ι R) (B : Matrix ι (Fin k) R) :
    (A*B).det = ∑ f : Fin k → ι, (A.submatrix id f).det * ∏ i, B (f i) i := by
  simp only [det_apply',Matrix.mul_apply,prod_univ_sum,mul_sum,Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  simp only [prod_mul_distrib,Finset.sum_mul,submatrix_apply,id_eq,mul_assoc]

theorem binet (A : Matrix (Fin k) ι R) (B : Matrix ι (Fin k) R) :
    (A*B).det = ∑ s : Index ι k, (A.submatrix id (pick s)).det * (B.submatrix (pick s) id).det := by
  rw [expansion]
  let g (f : Fin k → ι) := (A.submatrix id f).det * ∏ i, B (f i) i
  have he : (∑ f, g f) = ∑ f with Function.Injective f, g f := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro f _ hf
    have hn : ¬ Function.Injective f := fun h => hf (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hn
    have hz : (A.submatrix id f).det = 0 := det_zero_of_column_eq hne
      (fun r => by rw [submatrix_apply,submatrix_apply,hij])
    unfold g
    rw [hz,zero_mul]
  rw [he,sum_coords]
  apply sum_congr rfl
  intro s _
  rw [det_apply' (B.submatrix _ _),Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  change ((A.submatrix id (pick s)).submatrix id σ).det * (∏ i, B (pick s (σ i)) i) = _
  rw [det_permute',mul_comm _ (A.submatrix _ _).det,mul_assoc]
  rfl

end Compound

end PhaseTwo.ManuscriptPicard.Unipotent
