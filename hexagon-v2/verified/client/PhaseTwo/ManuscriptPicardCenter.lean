import PhaseTwo.ManuscriptPicardGeometric
import PhaseTwo.ManuscriptOrbitTranslationTorus

/-! # Diagonalizability of the finite central kernel from a torus -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

open _root_.PhaseTwo.ManuscriptOrbit.Translation

def CenterInTorus (G : AffineGroup K A) : Prop :=
  ∃ (r : ℕ) (T : G.Torus r), ∀ (R : Type) [CommRing R] [Algebra K R]
    (x : G.Point R), x ∈ Subgroup.center (G.Point R) →
      x ∈ ((Hull.incl T.τ.range).point (R := R)).range

theorem diagonal_torus [Module.Finite K C] {r : ℕ} (T : H.Torus r) (hj : j.ClosedImmersion)
    (ht : j.point N.generic ∈ ((Hull.incl T.τ.range).point (R := C)).range) : Diagonal N := by
  let z := j.point N.generic
  have h : MultiplicativePoint N z := by
    intro R _ _ x y
    exact map_mul (j.point (R := R)) _ _
  change z ∈ _ at ht
  let D := {c : C | N.GroupLike c}
  have he : Submodule.span K D = ⊤ := by
    apply top_unique
    intro c _
    obtain ⟨b,rfl⟩ := hj c
    change z.eval b ∈ _
    obtain ⟨v,hv⟩ := ht
    have hw : MultiplicativePoint N v := by
      intro R _ _ u w
      apply Hull.point_inj T.τ.range
      rw [map_mul]
      rw [←hv] at h
      exact h R u w
    rw [←hv]
    obtain ⟨q,hq⟩ := T.laurentMap_surjective (Hull.π T.τ.range b)
    change v.eval (Hull.π T.τ.range b) ∈ _
    have hq' : T.laurentMap q =
        ∑ i ∈ q.coeff.support, q.coeff i • T.characterCoord i := by
      rw [Torus.laurentMap,AddMonoidAlgebra.lift_apply,Finsupp.sum]
      rfl
    rw [←hq,hq',map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (show _ ∈ D from hw.group (T.characterCoord_groupLike i)))
  obtain ⟨s,hs,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := K) D).mp
    (by rw [he];exact Module.Finite.fg_top)
  exact ⟨s,fun _ h => hs h,hspan.symm.trans he⟩

theorem diagonal_center [Module.Finite K C] (h : CenterInTorus H) (hj : j.ClosedImmersion)
    (hc : j.point N.generic ∈ Subgroup.center (H.Point C)) : Diagonal N := by
  obtain ⟨r,T,ht⟩ := h
  exact diagonal_torus T hj (ht C _ hc)

end PhaseTwo.ManuscriptPicard.Unipotent
