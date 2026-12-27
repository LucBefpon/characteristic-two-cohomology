import PhaseTwo.ManuscriptEarlyLocalProjection

/-! # The polynomial homology factor with variables represented by squares -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Stabilization
open CharTwo.Local.Pairs MvPolynomial
variable {I J : Type} [CharP K 2] (D : Differential K (Q J K))

local notation "R" => Q (Slots I J) K
local notation "E" => Polynomial.extension I D
local notation "T" => total I D

theorem normalize_set {f : R} (hf : deriv I D f = 0) (s : Finset I) :
    ∃ g : R, deriv I D g = 0 ∧ (∀ a ∈ g.support, ∀ i ∈ s, Good i a) ∧
      ∃ y, deriv I D y = f - g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f,hf,fun _ _ i hi => (Finset.notMem_empty i hi).elim,0,
      by rw [map_zero,sub_self]⟩
  | @insert i s _ ih =>
    obtain ⟨g,hg,hn,y,hy⟩ := ih
    obtain ⟨w,hw⟩ := project_boundary D i hg
    refine ⟨project i g,project_closed D i hg,?_,y+w,?_⟩
    · intro a ha j hj
      obtain ⟨ha,hi⟩ := (support_project i a g).mp ha
      rcases Finset.mem_insert.mp hj with rfl|hjs
      · exact hi
      · exact hn _ ha _ hjs
    · rw [map_add,hy,hw,sub_add_sub_cancel]

def embedH : (E).H →ₐ[K] (T).H := (E).map (T) embed (embed_chain D)

omit [CharP K 2] in
theorem embed_injective : Function.Injective (embed (I := I) (J := J) (K := K)) := by
  intro f g h
  apply double_injective
  rw [← restrict_embed,h,restrict_embed]

theorem embedH_surj [Finite I] : Function.Surjective (embedH (I := I) D) := by
  intro x
  obtain ⟨f,rfl⟩ := (T).cls_surjective x
  let := Fintype.ofFinite I
  obtain ⟨g,hg,hn,y,hy⟩ := normalize_set D (f := f.val) f.property Finset.univ
  obtain ⟨p,hp⟩ := normal_in_range (show Normal g from fun a ha i => hn a ha i (Finset.mem_univ i))
  change embed p = g at hp
  have h : (E).d p = 0 := by
    apply embed_injective
    rw [← embed_chain,hp,map_zero]
    exact hg
  refine ⟨(E).cls ⟨p,h⟩,Eq.symm ((T).cls_eq_iff.mpr ⟨y,?_⟩)⟩
  change deriv I D y = f.val - embed p
  rw [hp,hy]

theorem embedH_inj : Function.Injective (embedH (I := I) D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨p,rfl⟩ := (E).cls_surjective x
  rw [embedH,Differential.map_cls] at hx
  obtain ⟨a,ha⟩ := (T).cls_eq_zero_iff.mp hx
  change (T).d a = embed p.val at ha
  have h : (E).d (restrict a) = double I (Q J K) p.val := by
    rw [restrict_chain,ha,restrict_embed]
  apply (Polynomial.cohomEquiv I D).injective
  rw [map_zero]
  apply MvPolynomial.ext
  intro i
  rw [Polynomial.cohomEquiv_coeff]
  apply D.cls_eq_zero_iff.mpr
  refine ⟨(restrict a).coeff (i+i),?_⟩
  rw [Polynomial.coefficientCycle_val,← Polynomial.extension_coeff,h,double_coeff]

def homology [Finite I] : MvPolynomial I D.H ≃ₐ[K] (T).H :=
  (Polynomial.cohomEquiv I D).symm.trans
    (AlgEquiv.ofBijective (embedH D) ⟨embedH_inj D,embedH_surj D⟩)

theorem homology_cls [Finite I] (p : (E).cycles) :
    homology D (Polynomial.cohomEquiv I D ((E).cls p)) =
      (T).cls ((E).mapCycles (T) embed (embed_chain D) p) := by
  rw [homology,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]; rfl

end Stabilization

end
end PhaseTwo.Manuscript.Local
